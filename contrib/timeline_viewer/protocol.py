"""Recorder v1 -> Lean wire initial state and external commands, separate from observations."""

from __future__ import annotations

from typing import Any

Record = dict[str, Any]
PILES = ("Hand", "Draw", "Discard", "Exhaust", "Play")
STREAMS = {
    "Shuffle": "shuffleRng", "MonsterAi": "monsterAiRng", "CombatTargets": "rng",
    "CombatEnergyCosts": "combatEnergyCostsRng", "CombatCardSelection": "combatCardSelectionRng",
    "CombatCardGeneration": "combatCardGenerationRng", "CombatPotionGeneration": "combatPotionGenerationRng",
    "CombatOrbs": "combatOrbsRng", "Niche": "nicheRng",
}
ACTIONS = {
    "PlayCardAction": "play_card", "UsePotionAction": "use_potion",
    "DiscardPotionGameAction": "discard_potion", "EndPlayerTurnAction": "end_turn",
    "UndoEndPlayerTurnAction": "undo_end_turn",
}


def classify(record: Record) -> str:
    """Classify execution once, never treat both enqueue and execution as player inputs."""
    kind = record["event_kind"]
    if kind == "action_before_execute":
        action = record["payload"]["action"]
        if action["action_class"] == "ReadyToBeginEnemyTurnAction":
            return "synchronization"
        if action["action_class"] in ACTIONS:
            return "external"
        return "unknown_action"
    if kind in {"player_choice_received", "event_option_chosen", "event_vote_changed", "map_vote_changed",
                "reward_selected", "card_reward_rerolled", "rewards_set_skipped", "rest_site_option_before",
                "treasure_votes_changed"}:
        return "external"
    if kind in {"player_choice_reserved", "action_ready_to_resume_after_choice", "action_resumed_in_queue",
                "action_resumed_after_choice", "action_enqueued", "action_cancelled"}:
        return "synchronization"
    if kind == "rng_consumed":
        return "rng"
    return "observation"


def action_input(action: Record) -> Record:
    kind = ACTIONS[action["action_class"]]
    if "input_kind" in action and action["input_kind"] != kind:
        raise ValueError(f"inconsistent input_kind for {action['action_class']}")
    result = {"kind": kind, "player": int(action["owner_id"]), "choices": []}
    if kind == "play_card":
        result.update(card=int(action["combat_card_index"]), entry=action["card_model_id"].removeprefix("CARD."),
                      target=action["target_id"])
    elif kind in ("use_potion", "discard_potion"):
        result["slot"] = int(action["potion_index"])
        if kind == "use_potion":
            result["target"] = action["target_id"]
    return result


def choice_input(payload: Record) -> Record:
    kind = payload["choice_type"]
    if kind == "CombatCard":
        result = {"type": "cards", "ids": [int(c["combat_card_index"]) for c in payload["combat_cards"]]}
    elif kind == "Index" and len(payload["indexes"]) == 1:
        index = payload["indexes"][0]
        result = {"type": "skipped"} if index == -1 else {"type": "index", "index": index}
    else:
        raise ValueError(f"unsupported choice: {kind}")
    return {"player": int(payload["player_net_id"]), "choice": payload["choice_id"], "result": result}


def streams(snapshot: Record) -> Record:
    raw = snapshot["run_state"]["run_rng_set"]["rngs"]
    result = {}
    for name in STREAMS:
        if name not in raw:
            raise ValueError(f"missing RNG: {name}")
        s = raw[name]
        fields = {"counter": s["counter"]}
        for key in ("s0", "s1", "s2", "s3"):
            word = s[key]
            if not isinstance(word, str) or not word.isdecimal() or not 0 <= int(word) < 2**64:
                raise ValueError(f"invalid {name}.{key} RNG word")
            fields[key] = word
        result[name] = fields
    return result


def _wire_card(card: Record, owner: int, instance: int) -> Record:
    if card.get("affliction") or card.get("enchantment") or card["energy_cost"]["has_local_modifiers"]:
        raise ValueError(f"unsupported initial modifiers on {card['id']}")
    return {"instanceId": instance, "ownerId": owner, "modelEntry": card["entry"],
            "upgradeLevel": card["current_upgrade_level"]}


def _creature(c: Record) -> Record:
    category, entry = c["model_id"].split(".", 1)
    result = {"id": c["combat_id"], "modelCategory": category, "modelEntry": entry,
              "side": c["side"].lower(), "currentHp": c["current_hp"], "maxHp": c["max_hp"],
              "block": c["block"], "powers": []}
    if c["powers"]:
        raise ValueError("expected pre-hook combat_setup, not an active combat with powers")
    if c["is_player"]:
        result["playerId"] = int(c["player_net_id"])
    elif c["is_pet"]:
        result["petOwnerId"] = int(c["pet_owner_net_id"])
    elif c["is_monster"]:
        machine = c["monster"]["move_state_machine"]
        if machine["performed_first_move"]:
            raise ValueError("already-running monster state at combat_setup")
        # The native log already has its initial node. Lean's log counts performed moves.
        result["monsterMoveId"] = machine["current_state_id"]
    return result


def initial(snapshot: Record) -> Record:
    run, combat = snapshot["run_state"], snapshot["combat_state"]
    if combat["current_side"] != "Player" or combat["round_number"] != 1 or combat["dominion_id"] is not None:
        raise ValueError("need a fresh non-Dread combat_setup")
    creatures = [_creature(c) for c in combat["creatures"]]
    if len({c["id"] for c in creatures}) != len(creatures):
        raise ValueError("duplicate creature ID")
    rng = streams(snapshot)
    wire = {field: rng[name] for name, field in STREAMS.items()}
    wire.update(combatId=int(combat["combat_id"]), historyStartsAtCombatStart=True,
                roomType=run["room_stack"][-1]["room_type"].lower(), ascensionLevel=run["ascension_level"],
                seed=run["run_rng_set"]["seed_u64"], actIndex=run["current_act_index"], totalFloors=run["total_floor"],
                allies=[c for c in creatures if c["side"] == "player"],
                enemies=[c for c in creatures if c["side"] == "enemy"], players=[], gold=[])
    players = {p["net_id"]: p for p in run["players"]}
    choice_ids = snapshot["synchronizer_ids"]["choice_ids"]
    if choice_ids and len(choice_ids) != len(players):
        raise ValueError("invalid choice synchronizer slot count")
    wire["nextChoiceIds"] = [[int(p["net_id"]), i] for p, i in zip(run["players"], choice_ids)]
    # Permanent cards and in-combat network indices are separate namespaces. Old
    # sessions have no deck_version_id; never infer it by matching identical cards.
    deck_ids = {}
    deck_id = 1 << 32
    decks = {}
    for player in run["players"]:
        pid = int(player["net_id"])
        decks[pid] = []
        for card in player["master_deck"]:
            decks[pid].append(_wire_card(card, pid, deck_id))
            if card.get("instance_id") is not None:
                deck_ids[card["instance_id"]] = deck_id
            deck_id += 1
    ids = set()
    for p in combat["players"]:
        rp = players[p["player_net_id"]]
        pid = int(rp["net_id"])
        if any(p["piles"][name] for name in PILES if name != "Draw") or p["orb_queue"]["orbs"]:
            raise ValueError("expected fresh piles and orb queue at combat_setup")
        draw = []
        for card in p["piles"]["Draw"]:
            cid = int(card["combat_card_index"])
            if cid in ids or not 0 <= cid < 2**32:
                raise ValueError(f"invalid combat card index {cid}")
            ids.add(cid)
            item = _wire_card(card, pid, cid)
            if card.get("deck_version_id") is not None:
                item["deckVersionId"] = deck_ids[card["deck_version_id"]]
            draw.append(item)
        wire["gold"].append([pid, rp["gold"]])
        wire["players"].append({
            "playerId": pid, "creatureId": p["creature_combat_id"], "characterEntry": p["character_id"].split(".")[1],
            "energy": p["energy"], "baseMaxEnergy": p["max_energy"], "stars": p["stars"], "turnNumber": p["turn_number"],
            "deck": decks[pid], "draw": draw, "nonCombatGenerationRng": rp["player_rng_set"]["NonCombatGeneration"],
            "relics": [{"modelEntry": r["entry"], "rarity": r["rarity"].lower(), "isMelted": r["is_melted"],
                        "counter": r["display_amount"]} for r in rp["relics"]],
            "potions": [{"modelEntry": slot.get("entry")} for slot in rp["potion_slots"]],
            "arrows": [{"status": slot["status"].lower(), "destroyAfterImpaled": slot["destroy_after_impaled"]}
                       for slot in p["arrows"] if slot["is_available"]],
        })
        if len(wire["players"][-1]["arrows"]) != len(p["arrows"]):
            raise ValueError("unsupported pre-impaled arrows at setup")
    if not wire["players"] or not wire["enemies"]:
        raise ValueError("incomplete combat_setup")
    wire["nextInstanceId"] = max(ids, default=-1) + 1
    return wire


def observed(snapshot: Record, outcome: str) -> Record:
    cs = snapshot["combat_state"]
    players = {p["net_id"]: p for p in snapshot["run_state"]["players"]}
    result = {"outcome": outcome, "current_side": cs["current_side"], "round_number": cs["round_number"],
              "players": {}, "creatures": {}, "rng": streams(snapshot)}
    for c in cs["creatures"]:
        powers = {p["entry"]: p["amount"] for p in c["powers"]}
        if len(powers) != len(c["powers"]):
            raise ValueError(f"non-unique power instances on creature {c['combat_id']}")
        result["creatures"][str(c["combat_id"])] = {
            "model": c["model_id"].split(".")[1], "block": c["block"], "current_hp": c["current_hp"],
            "max_hp": c["max_hp"], "powers": powers}
    for p in cs["players"]:
        pid = p["player_net_id"]
        result["players"][pid] = {
            "turn_number": p["turn_number"], "energy": p["energy"], "stars": p["stars"],
            "potions": [slot.get("entry") for slot in players[pid]["potion_slots"]],
            "piles": {k: [[c["entry"], c["current_upgrade_level"]] for c in p["piles"][k]] for k in PILES}}
    return result


def terminal(state: Record) -> Record:
    """Native cleanup destroys piles/powers, Lean retains them. Compare only shared end-of-room fields."""
    return {"outcome": state["outcome"], "round_number": state["round_number"], "rng": state["rng"],
            "creatures": {cid: {k: c[k] for k in ("model", "current_hp", "max_hp")}
                          for cid, c in state["creatures"].items() if c["current_hp"] > 0},
            "players": {pid: {"potions": p["potions"]} for pid, p in state["players"].items()}}
