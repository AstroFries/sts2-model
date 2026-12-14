#!/usr/bin/env python3
"""
Timeline projections for Track A recordings. Prediction and residual checks compare
normalized combat snapshots in memory, not the original records. Slim files omit
inputs and private state; use recording.py for lossless archive restoration.
"""

from __future__ import annotations

import argparse
import copy
import gzip
import json
import re
import time
from contextlib import closing
from pathlib import Path
from typing import Any

if __package__:
    from .recording import DELTA_SUFFIX, recording_lines
else:
    from recording import DELTA_SUFFIX, recording_lines

ROOT_DIR = Path(__file__).resolve().parents[2]
CATALOG_DIR = ROOT_DIR / "Sts2Model" / "Catalog"
CARDS_DIR = ROOT_DIR / "Sts2Model" / "Content" / "Cards"
BEHAVIOR_INVENTORY_JSON = ROOT_DIR / "docs" / "model_behavior_inventory.json"

PILES = ("Hand", "Draw", "Discard", "Exhaust", "Play")


# ============================================================================
# 1. Current checkout's Lean 4 catalogs (not the recorded build).
# ============================================================================

class LeanCatalog:
    """Load card program coverage and catalog metadata for viewer annotations."""

    def __init__(self) -> None:
        self.cards: set[str] = set()
        self.relics: dict[str, dict[str, Any]] = {}
        self.powers: dict[str, dict[str, Any]] = {}
        self.temporary_powers: dict[str, dict[str, Any]] = {}
        self.behavior_inventory: dict[str, dict[str, Any]] = {}
        self.modeled_cards: set[str] = set()
        self._load()

    def _load(self) -> None:
        # Only count top-level CardDef records, not nested effects or hook records.
        card_def = re.compile(r'^  \{ id := "([A-Z0-9_]+)"\s*, className := ', re.MULTILINE)
        for path in CARDS_DIR.glob("*.lean"):
            parts = card_def.split(path.read_text(encoding="utf-8"))
            for entry, body in zip(parts[1::2], parts[2::2]):
                self.cards.add(entry)
                if "\n  , onPlay := some " in body:
                    self.modeled_cards.add(entry)

        # Parse Relics.lean: ⟨"AKABEKO", "Akabeko", .uncommon⟩
        relics_lean = CATALOG_DIR / "Relics.lean"
        if relics_lean.exists():
            pattern = re.compile(
                r'⟨"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*\.([a-zA-Z0-9_]+)⟩'
            )
            for m in pattern.finditer(relics_lean.read_text(encoding="utf-8")):
                rid = m.group(1)
                self.relics[rid] = {
                    "id": f"RELIC.{rid}",
                    "entry": rid,
                    "class_name": m.group(2),
                    "rarity": self._cap_enum(m.group(3)),
                }

        # Parse Powers.lean: ⟨"ACCELERANT_POWER", "AccelerantPower", .buff, .counter, .none, false⟩
        powers_lean = CATALOG_DIR / "Powers.lean"
        if powers_lean.exists():
            pattern = re.compile(
                r'⟨"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*\.([a-zA-Z0-9_]+)\s*,'
                r'\s*\.([a-zA-Z0-9_]+)\s*,\s*\.([a-zA-Z0-9_]+)\s*,\s*(true|false)⟩'
            )
            for m in pattern.finditer(powers_lean.read_text(encoding="utf-8")):
                pid = m.group(1)
                self.powers[pid] = {
                    "id": f"POWER.{pid}",
                    "entry": pid,
                    "class_name": m.group(2),
                    "type": self._cap_enum(m.group(3)),
                    "stack_type": self._cap_enum(m.group(4)),
                    "instance_type": self._cap_enum(m.group(5)),
                    "allow_negative": m.group(6) == "true",
                }

        # Parse TemporaryPowers.lean: | "ANTICIPATE_POWER" => some ("DEXTERITY_POWER", 1)
        temp_powers_lean = CATALOG_DIR / "TemporaryPowers.lean"
        if temp_powers_lean.exists():
            pattern = re.compile(r'\|\s*"([^"]+)"\s*=>\s*some\s*\("([^"]+)"\s*,\s*(-?\d+)\)')
            for m in pattern.finditer(temp_powers_lean.read_text(encoding="utf-8")):
                t_id, linked_stat, sign_str = m.group(1), m.group(2), m.group(3)
                self.temporary_powers[t_id] = {
                    "linked_power": linked_stat,
                    "sign": int(sign_str),
                }

        if BEHAVIOR_INVENTORY_JSON.exists():
            try:
                inv = json.loads(BEHAVIOR_INVENTORY_JSON.read_text(encoding="utf-8"))
                for d in inv.get("definitions", []):
                    entry_id = d.get("id")
                    if entry_id:
                        self.behavior_inventory[entry_id] = {
                            "kind": d.get("kind"),
                            "id": entry_id,
                            "class_name": d.get("className"),
                            "source": d.get("source"),
                            "line": d.get("line"),
                            "direct_base": d.get("directBase"),
                            "overrides": [
                                f"{ov.get('name')} (L{ov.get('line')})"
                                for ov in (d.get("overrides") or [])
                            ],
                        }
            except Exception:
                pass

    @staticmethod
    def _cap_enum(val: str) -> str:
        if not val:
            return val
        return val[0].upper() + val[1:]


# ============================================================================
# 2. Compact Combat State Representation (Catalog-Stripped Canonical Form)
# ============================================================================

def normalize_combat_state(raw_cs: dict[str, Any] | None) -> dict[str, Any] | None:
    """
    Project selected combat fields for the viewer; omitted state is not recoverable from Slim.
    """
    if not raw_cs:
        return None

    creatures = []
    for c in raw_cs.get("creatures") or []:
        powers = []
        for p in c.get("powers") or []:
            p_item: dict[str, Any] = {
                "id": p.get("id"),
                "entry": p.get("entry"),
                "amount": p.get("amount", 0),
            }
            if p.get("amount_on_turn_start") not in (None, p.get("amount", 0)):
                p_item["amount_on_turn_start"] = p.get("amount_on_turn_start")
            if p.get("skip_next_duration_tick"):
                p_item["skip_next_duration_tick"] = True
            if p.get("applier_combat_id") is not None:
                p_item["applier_combat_id"] = p.get("applier_combat_id")
            if p.get("target_combat_id") is not None:
                p_item["target_combat_id"] = p.get("target_combat_id")
            if p.get("internal_data"):
                p_item["internal_data"] = p.get("internal_data")
            if p.get("custom_fields"):
                p_item["custom_fields"] = p.get("custom_fields")
            powers.append(p_item)

        c_item: dict[str, Any] = {
            "combat_id": c.get("combat_id"),
            "model_id": c.get("model_id"),
            "side": c.get("side"),
            "slot_name": c.get("slot_name"),
            "is_player": c.get("is_player", False),
            "is_monster": c.get("is_monster", False),
            "is_pet": c.get("is_pet", False),
            "player_net_id": c.get("player_net_id"),
            "pet_owner_net_id": c.get("pet_owner_net_id"),
            "is_alive": c.get("is_alive", True),
            "current_hp": c.get("current_hp", 0),
            "max_hp": c.get("max_hp", 0),
            "block": c.get("block", 0),
            "powers": powers,
        }
        monster = c.get("monster")
        if monster:
            nm = monster.get("next_move") or {}
            msm = monster.get("move_state_machine") or {}
            c_item["monster_move"] = {
                "next_move_id": nm.get("id"),
                "intents": nm.get("intents") or [],
                "current_state_id": msm.get("current_state_id"),
                "performed_first_move": msm.get("performed_first_move"),
                "state_log": msm.get("state_log") or [],
                "spawned_this_turn": monster.get("spawned_this_turn", False),
            }
        creatures.append(c_item)

    players = []
    for pl in raw_cs.get("players") or []:
        piles_raw = pl.get("piles") or {}
        piles_norm: dict[str, list[dict[str, Any]]] = {}
        for pk in PILES:
            cards_list = []
            for card in piles_raw.get(pk) or []:
                ec = card.get("energy_cost") or {}
                sc = card.get("star_cost") or {}
                c_obj: dict[str, Any] = {
                    "combat_card_index": card.get("combat_card_index"),
                    "id": card.get("id"),
                    "entry": card.get("entry"),
                    "upgrade": card.get("current_upgrade_level", 0),
                    "cost": ec.get("amount_to_spend", ec.get("base", ec.get("canonical", 0))),
                    "base_cost": ec.get("base", ec.get("canonical", 0)),
                    "costs_x": ec.get("costs_x", False),
                }
                if ec.get("local_modifiers"):
                    c_obj["local_modifiers"] = ec["local_modifiers"]
                if sc.get("current", -1) >= 0 or sc.get("costs_x"):
                    c_obj["star_cost"] = sc.get("current", -1)
                    c_obj["star_costs_x"] = sc.get("costs_x", False)
                if card.get("keywords"):
                    c_obj["keywords"] = card["keywords"]
                if card.get("affliction"):
                    c_obj["affliction"] = card["affliction"]
                if card.get("enchantment"):
                    c_obj["enchantment"] = card["enchantment"]
                if card.get("base_replay_count", 0) or card.get("extra_replay_this_turn", 0):
                    c_obj["replay"] = card.get("base_replay_count", 0) + card.get("extra_replay_this_turn", 0)
                if card.get("exhaust_on_next_play"):
                    c_obj["exhaust_on_next_play"] = True
                if card.get("should_retain_this_turn"):
                    c_obj["retain_turn"] = True
                if card.get("is_sly_this_turn"):
                    c_obj["sly_turn"] = True
                cards_list.append(c_obj)
            piles_norm[pk] = cards_list

        players.append({
            "player_net_id": pl.get("player_net_id"),
            "character_id": pl.get("character_id"),
            "creature_combat_id": pl.get("creature_combat_id"),
            "turn_number": pl.get("turn_number", 1),
            "phase": pl.get("phase", "None"),
            "energy": pl.get("energy", 0),
            "max_energy": pl.get("max_energy", 3),
            "stars": pl.get("stars", 0),
            "is_osty_alive": pl.get("is_osty_alive", False),
            "osty_combat_id": pl.get("osty_combat_id"),
            "piles": piles_norm,
            "orbs": (pl.get("orb_queue") or {}).get("orbs") or [],
            "orb_capacity": (pl.get("orb_queue") or {}).get("capacity", 0),
            "arrows": pl.get("arrows") or [],
        })

    return {
        "round_number": raw_cs.get("round_number", 1),
        "current_side": raw_cs.get("current_side", "Player"),
        "encounter_id": raw_cs.get("encounter_id"),
        "is_in_progress": raw_cs.get("is_in_progress", True),
        "is_ending": raw_cs.get("is_ending", False),
        "creatures": creatures,
        "players": players,
    }


def normalize_run_summary(raw_rs: dict[str, Any] | None) -> dict[str, Any] | None:
    if not raw_rs:
        return None
    players = []
    for pl in raw_rs.get("players") or []:
        players.append({
            "net_id": pl.get("net_id"),
            "character_id": pl.get("character_id"),
            "current_hp": pl.get("current_hp"),
            "max_hp": pl.get("max_hp"),
            "gold": pl.get("gold"),
            "max_energy": pl.get("max_energy"),
            "deck_count": len(pl.get("master_deck") or []),
            "master_deck": [
                {
                    "id": c.get("id"),
                    "entry": c.get("entry"),
                    "upgrade": c.get("current_upgrade_level", 0),
                    "enchantment": c.get("enchantment"),
                }
                for c in (pl.get("master_deck") or [])
            ],
            "relics": [
                {
                    "id": r.get("id"),
                    "entry": r.get("entry"),
                    "counter": r.get("display_amount", 0),
                    "status": r.get("status"),
                    "is_melted": r.get("is_melted", False),
                }
                for r in (pl.get("relics") or [])
            ],
            "potions": [
                p.get("entry") if p.get("has_potion") else None
                for p in (pl.get("potion_slots") or [])
            ],
        })
    return {
        "current_act_index": raw_rs.get("current_act_index", 0),
        "act_id": raw_rs.get("act_id"),
        "act_floor": raw_rs.get("act_floor", 0),
        "total_floor": raw_rs.get("total_floor", 0),
        "ascension_level": raw_rs.get("ascension_level", 0),
        "current_map_coord": raw_rs.get("current_map_coord"),
        "current_map_point_type": raw_rs.get("current_map_point_type"),
        "room_stack": raw_rs.get("room_stack") or [],
        "players": players,
    }


# ============================================================================
# 3. `Sts2Model` Predictive Transition Simulator & Residual Computer
# ============================================================================

_ACTION_CARD_INDEX_RE = re.compile(r"\bindex:\s*(\d+)")
_DURATION_SKIP_POWERS = frozenset({"VULNERABLE_POWER", "WEAK_POWER", "FRAIL_POWER"})


def predict_next_combat_state(
    prev_cs: dict[str, Any] | None,
    event_kind: str,
    payload: dict[str, Any] | None,
    action_queues: dict[str, Any] | None = None,
    catalog: LeanCatalog | None = None,
) -> tuple[dict[str, Any] | None, str]:
    """
    Applies `Sts2Model` deterministic combat transition laws to predict `S_hat_t`
    from `(prev_cs, event_kind, payload)`.
    Returns `(predicted_cs, rule_applied_description)`.
    """
    if prev_cs is None:
        return None, "no_prev_combat_state"

    pred = copy.deepcopy(prev_cs)
    payload = payload or {}

    # 1. Pure observer / lifecycle wrapper events do not mutate combat state
    if event_kind in (
        "action_enqueued",
        "action_before_execute",
        "action_paused_for_player_choice",
        "action_ready_to_resume_after_choice",
        "action_resumed_in_queue",
        "action_resumed_after_choice",
        "action_just_before_finished",
        "action_after_execute",
        "player_choice_received",
        "card_select_cmd_choice",
        "player_ended_turn",
        "player_unended_turn",
        "about_to_switch_to_enemy_turn",
        "combat_began",
        "room_entered",
    ):
        return pred, f"Sts2Model.noop({event_kind})"

    if event_kind == "turn_started":
        if pred.get("current_side") == "Player":
            for pl in pred["players"]:
                pl["phase"] = "Play"
        return pred, "Sts2Model.TurnLoop.turnStarted"

    if event_kind == "turn_ended":
        return pred, "Sts2Model.TurnLoop.turnEnded"

    if event_kind == "checksum_generated":
        ctx = str(payload.get("context") or "")
        if ctx.startswith("finished action execution PlayCardAction"):
            # At end of PlayCardAction, the played card in Play pile moves to Discard (or Exhaust)
            for pl in pred["players"]:
                play_pile = pl["piles"]["Play"]
                while play_pile:
                    moved = play_pile.pop(0)
                    kws = moved.get("keywords") or []
                    Exhaust = "Exhaust" in kws or moved.get("exhaust_on_next_play", False)
                    if "local_modifiers" in moved:
                        rem = [
                            m for m in moved["local_modifiers"]
                            if "WhenPlayed" not in str(m.get("Expiration", ""))
                        ]
                        if rem:
                            moved["local_modifiers"] = rem
                        else:
                            moved.pop("local_modifiers", None)
                            moved["cost"] = moved.get("base_cost", moved["cost"])
                    target_pile = "Exhaust" if Exhaust else "Discard"
                    pl["piles"][target_pile].append(moved)
            return pred, "Sts2Model.CardPiles.completePlayCardAction"
        return pred, "Sts2Model.ChecksumTracker.verify"

    # 2. CombatHistoryEntry micro-step transitions (mirroring Sts2Model/Command/*.lean)
    if event_kind == "combat_history_entry":
        he = payload.get("history_entry") or {}
        etype = he.get("entry_type", "")
        actor = he.get("actor") or {}
        actor_pid = actor.get("player_net_id")
        actor_cid = actor.get("combat_id")

        if etype == "EnergySpentEntry":
            # In STS2 C#, EnergySpentEntry is logged before CardPlayStartedEntry; state reflects
            # the spent energy together with the Hand -> Play transition on CardPlayStartedEntry.
            return pred, "Sts2Model.PlayerCmd.logEnergySpent"

        if etype == "StarsModifiedEntry":
            # Regent.modifyStars: stars' = max(0, stars + amount)
            amt = he.get("amount", 0)
            for pl in pred["players"]:
                if pl["player_net_id"] == actor_pid:
                    pl["stars"] = max(0, pl["stars"] + amt)
            return pred, f"Sts2Model.Regent.modifyStars({amt})"

        if etype == "CardPlayStartedEntry":
            # CardCmd.moveToPlayPile + resource deduction (matches exact combat_card_index from active PlayCardAction)
            cp = he.get("card_play") or {}
            pid = cp.get("player_net_id") or actor_pid
            card_id = cp.get("card_id")
            upg_lvl = cp.get("card_upgrade_level")
            res = cp.get("resources") or {}
            e_spent = res.get("energy_spent", 0)
            target_card_idx: int | None = None
            if action_queues:
                cur_act = action_queues.get("currently_running_action") or {}
                m_idx = _ACTION_CARD_INDEX_RE.search(str(cur_act.get("summary") or ""))
                if m_idx:
                    target_card_idx = int(m_idx.group(1))
            for pl in pred["players"]:
                if pl["player_net_id"] == pid:
                    if e_spent > 0:
                        pl["energy"] = max(0, pl["energy"] - e_spent)
                    hand = pl["piles"]["Hand"]
                    chosen_pos: int | None = None
                    if target_card_idx is not None:
                        for idx, c in enumerate(hand):
                            if c.get("combat_card_index") == target_card_idx:
                                chosen_pos = idx
                                break
                    if chosen_pos is None:
                        for idx, c in enumerate(hand):
                            if c["id"] == card_id and (upg_lvl is None or c.get("upgrade") == upg_lvl):
                                chosen_pos = idx
                                break
                    if chosen_pos is None:
                        for idx, c in enumerate(hand):
                            if c["id"] == card_id:
                                chosen_pos = idx
                                break
                    if chosen_pos is not None:
                        moved = hand.pop(chosen_pos)
                        pl["piles"]["Play"].append(moved)
            return pred, f"Sts2Model.CardPiles.handToPlay({card_id}, E=-{e_spent})"

        if etype == "CardPlayFinishedEntry":
            # Logged right before AfterCardPlayed hook and final Play -> ResultPile move
            cp = he.get("card_play") or {}
            card_id = cp.get("card_id")
            return pred, f"Sts2Model.CardCmd.logCardPlayFinished({card_id})"

        if etype == "DamageReceivedEntry":
            # DamagePipeline.damageSingleTarget: block' = block - blocked, hp' = max(0, hp - unblocked)
            dr = he.get("damage_result") or {}
            rec_cid = he.get("receiver_combat_id")
            blocked = dr.get("blocked_damage", 0)
            unblocked = dr.get("unblocked_damage", 0)
            for cr in pred["creatures"]:
                if cr["combat_id"] == rec_cid:
                    cr["block"] = max(0, cr["block"] - blocked)
                    cr["current_hp"] = max(0, cr["current_hp"] - unblocked)
                    cr["is_alive"] = cr["current_hp"] > 0
                    break
            return pred, f"Sts2Model.DamagePipeline.apply(target={rec_cid}, blk=-{blocked}, hp=-{unblocked})"

        if etype == "CreatureAttackedEntry":
            # Logged after DamageReceivedEntry per target; state already updated by DamageReceivedEntry
            return pred, "Sts2Model.AttackCommand.afterAttackSummary"

        if etype == "BlockGainedEntry":
            # CreatureCmd.gainBlock: block' = block + amount
            rec_cid = he.get("receiver_combat_id")
            amt = he.get("amount", 0)
            for cr in pred["creatures"]:
                if cr["combat_id"] == rec_cid:
                    cr["block"] = cr["block"] + amt
                    break
            return pred, f"Sts2Model.CreatureCmd.gainBlock(target={rec_cid}, +{amt})"

        if etype == "CardDrawnEntry":
            # CardPiles.drawOne: top of Draw -> bottom of Hand
            card_raw = he.get("card") or {}
            cid = card_raw.get("combat_card_index")
            card_id = card_raw.get("id")
            for pl in pred["players"]:
                if pl["player_net_id"] == actor_pid:
                    draw_pile = pl["piles"]["Draw"]
                    found_idx = None
                    for idx, c in enumerate(draw_pile):
                        if (cid is not None and c.get("combat_card_index") == cid) or c["id"] == card_id:
                            found_idx = idx
                            break
                    if found_idx is not None:
                        drawn = draw_pile.pop(found_idx)
                        pl["piles"]["Hand"].append(drawn)
            return pred, f"Sts2Model.CardPiles.draw({card_id})"

        if etype in ("CardDiscardedEntry", "CardExhaustedEntry"):
            target_pile = "Discard" if etype == "CardDiscardedEntry" else "Exhaust"
            card_raw = he.get("card") or {}
            cid = card_raw.get("combat_card_index")
            card_id = card_raw.get("id")
            for pl in pred["players"]:
                if pl["player_net_id"] == actor_pid:
                    for src_name in ("Hand", "Play", "Draw", "Discard"):
                        if src_name == target_pile:
                            continue
                        src = pl["piles"][src_name]
                        found_idx = None
                        for idx, c in enumerate(src):
                            if (cid is not None and c.get("combat_card_index") == cid) or c["id"] == card_id:
                                found_idx = idx
                                break
                        if found_idx is not None:
                            moved = src.pop(found_idx)
                            pl["piles"][target_pile].append(moved)
                            break
            return pred, f"Sts2Model.CardPiles.moveTo{target_pile}({card_id})"

        if etype == "PowerReceivedEntry":
            # PowerCmd.applyPower + HookEffects.applyPowerById (skipNew) + TemporaryPowers.temporaryPowerLink
            power_id = he.get("power_id")
            power_entry = power_id.split(".")[-1] if power_id else ""
            new_amt = he.get("power_current_amount")
            delta_amt = int(he.get("amount", 0))
            applier_cid = he.get("applier_combat_id")
            applier_is_enemy = any(
                c["combat_id"] == applier_cid and c.get("side") == "Enemy"
                for c in pred["creatures"]
            )
            for cr in pred["creatures"]:
                if cr["combat_id"] == actor_cid:
                    existing = None
                    for p in cr["powers"]:
                        if p["id"] == power_id:
                            existing = p
                            break
                    if existing is not None:
                        existing["amount"] = new_amt if new_amt is not None else (existing["amount"] + delta_amt)
                        if existing["amount"] == 0:
                            cr["powers"].remove(existing)
                    elif (new_amt or delta_amt) != 0:
                        p_new: dict[str, Any] = {
                            "id": power_id,
                            "entry": power_entry,
                            "amount": new_amt if new_amt is not None else delta_amt,
                            "amount_on_turn_start": 0,
                        }
                        # Sts2Model/Command/HookEffects.lean L24: skipNew sets skipNextDurationTick := true
                        if (
                            power_entry in _DURATION_SKIP_POWERS
                            and pred.get("current_side") == "Enemy"
                            and applier_is_enemy
                        ):
                            p_new["skip_next_duration_tick"] = True
                        if applier_cid is not None:
                            p_new["applier_combat_id"] = applier_cid
                        cr["powers"].append(p_new)
                    break
            temp_link = (catalog.temporary_powers.get(power_entry) if catalog else None)
            if temp_link:
                return (
                    pred,
                    f"Sts2Model.PowerCmd.apply({power_id}, delta={delta_amt}, TemporaryPowers->{temp_link['linked_power']}*{temp_link['sign']})",
                )
            return pred, f"Sts2Model.PowerCmd.apply({power_id}, delta={delta_amt})"

        if etype == "MonsterPerformedMoveEntry":
            for cr in pred["creatures"]:
                if cr["combat_id"] == actor_cid and isinstance(cr.get("monster_move"), dict):
                    cr["monster_move"]["performed_first_move"] = True
                    break
            return pred, f"Sts2Model.MonsterAI.performedMove(actor={actor_cid})"

        if etype == "ArrowShotEntry":
            # Fool.shootArrow: first Available arrow -> Impaled
            for pl in pred["players"]:
                if pl["player_net_id"] == actor_pid:
                    for arr in pl["arrows"]:
                        if arr.get("is_available"):
                            arr["status"] = he.get("arrow_status", "Impaled")
                            arr["is_available"] = False
                            break
            return pred, "Sts2Model.Fool.shootArrow"

        return pred, f"Sts2Model.historyEntry({etype})"

    return pred, f"Sts2Model.passthrough({event_kind})"


_NO_DIFF = object()


def compute_residual(predicted: Any, actual: Any) -> Any:
    """
    Computes the minimal recursive residual `Delta = actual (-) predicted`.
    Returns `None` when `predicted == actual` (0-byte exact Lean 4 prediction!).
    """
    res = _compute_residual_inner(predicted, actual)
    return None if res is _NO_DIFF else res


def _compute_residual_inner(predicted: Any, actual: Any) -> Any:
    if type(predicted) is type(actual) and predicted == actual:
        return _NO_DIFF

    if type(predicted) is not type(actual):
        return actual

    if isinstance(actual, dict):
        diff: dict[str, Any] = {}
        all_keys = set(predicted.keys()) | set(actual.keys())
        for k in sorted(all_keys):
            if k not in predicted:
                diff[k] = actual[k]
            elif k not in actual:
                diff[k] = {"__deleted__": True}
            else:
                sub = _compute_residual_inner(predicted[k], actual[k])
                if sub is not _NO_DIFF:
                    diff[k] = sub
        return diff if diff else _NO_DIFF

    if isinstance(actual, list):
        if (
            actual
            and predicted
            and isinstance(actual[0], dict)
            and isinstance(predicted[0], dict)
        ):
            key_field = None
            for candidate in ("combat_id", "player_net_id"):
                if candidate in actual[0] and candidate in predicted[0]:
                    key_field = candidate
                    break
            if key_field and len(actual) == len(predicted):
                pred_keys = [x.get(key_field) for x in predicted]
                act_keys = [x.get(key_field) for x in actual]
                if pred_keys == act_keys:
                    list_diff: dict[str, Any] = {}
                    for idx, (p_item, a_item) in enumerate(zip(predicted, actual)):
                        sub = _compute_residual_inner(p_item, a_item)
                        if sub is not _NO_DIFF:
                            list_diff[str(idx)] = sub
                    if list_diff:
                        return {"__list_patch__": list_diff}
                    return _NO_DIFF
        return actual

    return actual


def apply_residual(predicted: Any, residual: Any) -> Any:
    """
    Reconstructs `actual = predicted (+) residual` losslessly.
    """
    if residual is None:
        return copy.deepcopy(predicted)
    return _apply_residual_inner(predicted, residual)


def _apply_residual_inner(predicted: Any, residual: Any) -> Any:
    if isinstance(residual, dict):
        if "__list_patch__" in residual and isinstance(predicted, list):
            out_list = copy.deepcopy(predicted)
            for idx_str, item_patch in residual["__list_patch__"].items():
                idx = int(idx_str)
                out_list[idx] = _apply_residual_inner(out_list[idx], item_patch)
            return out_list

        if isinstance(predicted, dict):
            out_dict = copy.deepcopy(predicted)
            for k, v in residual.items():
                if isinstance(v, dict) and v.get("__deleted__") is True:
                    out_dict.pop(k, None)
                elif k in out_dict:
                    out_dict[k] = _apply_residual_inner(out_dict[k], v)
                else:
                    out_dict[k] = copy.deepcopy(v)
            return out_dict

    return copy.deepcopy(residual)


# ============================================================================
# 4. Full Run Compressor & Roundtrip Verifier
# ============================================================================

def build_slim_doc(source_file: str, run_snapshots: list[dict[str, Any]], steps: list[dict[str, Any]],
                   version_metadata: dict[str, Any] | None) -> dict[str, Any]:
    """Build the pure semantic Slim JSON document (without reconstructed `combat_state_full`)."""
    return {
        "schema": "sts2_ideal.lean_slim_trace.v1",
        "source_file": source_file,
        "version_metadata": version_metadata,
        "run_snapshots": run_snapshots,
        "steps": [
            {
                "seq": s["seq"],
                "c": s["combat_index"],
                "s": s["combat_step_idx"],
                "k": s["event_kind"],
                "m": s["compression_mode"],
                "fnv": s["fnv1a_hex"],
                "r_ref": s["run_snapshot_ref"],
                "d": s["combat_delta"],
                "lbl": s["label"],
            }
            for s in steps
        ],
    }


def compress_recording(ndjson_path: Path, catalog: LeanCatalog | None = None) -> dict[str, Any]:
    """
    Decode Track A records, then build and verify the viewer's combat projection.
    """
    t0 = time.perf_counter()
    catalog = catalog or LeanCatalog()
    raw_file_bytes = 0
    version_metadata = None

    steps: list[dict[str, Any]] = []
    run_snapshots: list[dict[str, Any]] = []

    prev_combat_idx = 0
    prev_combat_state: dict[str, Any] | None = None
    prev_run_summary: dict[str, Any] | None = None

    exact_count = 0
    residual_count = 0
    keyframe_count = 0
    roundtrip_verified = 0
    raw_combat_state_bytes = 0
    raw_run_state_bytes = 0
    compressed_state_bytes = 0

    with closing(recording_lines(ndjson_path)) as lines:
        for line_num, raw_line in enumerate(lines, 1):
            raw_file_bytes += len(raw_line)
            if raw_line.isspace():
                continue
            record = json.loads(raw_line)
            if not steps:
                version_metadata = record.get("version_metadata")
            seq = record.get("seq", line_num)
            event_kind = record.get("event_kind", "unknown")
            combat_idx = record.get("combat_index", 0)
            combat_step_idx = record.get("combat_step_idx", 0)
            active_action_id = record.get("active_action_id")
            active_action_class = record.get("active_action_class")
            payload = record.get("payload") or {}
            st = record.get("state_snapshot") or {}

            raw_rs = st.get("run_state")
            raw_cs = st.get("combat_state")
            if raw_rs is not None:
                raw_run_state_bytes += len(json.dumps(raw_rs, ensure_ascii=False))
            if raw_cs is not None:
                raw_combat_state_bytes += len(json.dumps(raw_cs, ensure_ascii=False))

            # The audit channel has no snapshot. Never reset a projection or
            # report a prediction hit just because a draw was logged.
            audit_only = event_kind == "rng_consumed" and not st
            run_snap_ref: int | None = None
            if not audit_only:
                norm_rs = normalize_run_summary(raw_rs)
                run_delta = compute_residual(prev_run_summary, norm_rs)
                if prev_run_summary is None or run_delta is not None:
                    run_snap_ref = len(run_snapshots)
                    run_snapshots.append(norm_rs or {})
                    prev_run_summary = norm_rs

            # Combat-level Python projection (not the differential replay).
            norm_cs = normalize_combat_state(raw_cs)
            if combat_idx != prev_combat_idx:
                prev_combat_state = None
                prev_combat_idx = combat_idx

            if audit_only:
                mode = "audit"
                rule_desc = "RNG audit"
                cs_payload = None
            elif norm_cs is None:
                mode = "out_of_combat"
                rule_desc = "Sts2Model.Run.outOfCombat"
                cs_payload = None
                keyframe_count += 1
            elif prev_combat_state is None or event_kind == "combat_setup":
                mode = "keyframe"
                rule_desc = "Sts2Model.Combat.initialKeyframe(S_0)"
                cs_payload = norm_cs
                keyframe_count += 1
            else:
                predicted_cs, rule_desc = predict_next_combat_state(
                    prev_combat_state,
                    event_kind,
                    payload,
                    action_queues=st.get("action_queues"),
                    catalog=catalog,
                )
                residual = compute_residual(predicted_cs, norm_cs)
                # Losslessly reconstruct and verify immediately!
                reconstructed = apply_residual(predicted_cs, residual)
                if reconstructed != norm_cs:
                    raise AssertionError(f"Lossless reconstruction mismatch at seq={seq} ({event_kind})!")
                roundtrip_verified += 1

                if residual is None:
                    mode = "lean_exact"
                    cs_payload = None
                    exact_count += 1
                else:
                    mode = "lean_residual"
                    cs_payload = residual
                    residual_count += 1

            if not audit_only:
                prev_combat_state = norm_cs

            cs_bytes = len(json.dumps(cs_payload, ensure_ascii=False)) if cs_payload is not None else 0
            compressed_state_bytes += cs_bytes

            # Build compact human-readable label & summary for Timeline Viewer
            summary_info = summarize_event(event_kind, payload, norm_cs, catalog)

            steps.append({
                "seq": seq,
                "timestamp_utc": record.get("timestamp_utc"),
                "combat_index": combat_idx,
                "combat_step_idx": combat_step_idx,
                "active_action_id": active_action_id,
                "active_action_class": active_action_class,
                "event_kind": event_kind,
                "label": summary_info["label"],
                "category": summary_info["category"],
                "detail": summary_info["detail"],
                "card_entry": summary_info.get("card_entry"),
                "has_on_play": summary_info.get("has_on_play"),
                "behavior_meta": summary_info.get("behavior_meta"),
                "fnv1a_hex": st.get("fnv1a_checksum_hex"),
                "compression_mode": mode,
                "lean_rule": rule_desc,
                "stored_state_bytes": cs_bytes,
                "run_snapshot_ref": run_snap_ref,
                "combat_delta": cs_payload,
                "combat_state_full": norm_cs,
                "action_queues": summarize_queues(st.get("action_queues")),
            })

    # Compute overall compression metrics
    slim_doc = build_slim_doc(ndjson_path.name, run_snapshots, steps, version_metadata)
    slim_bytes = json.dumps(slim_doc, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    slim_json_bytes = len(slim_bytes)
    slim_gzip_bytes = len(gzip.compress(slim_bytes))

    combat_steps_total = exact_count + residual_count
    exact_ratio = (exact_count / combat_steps_total * 100.0) if combat_steps_total > 0 else 0.0
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    # Group combats for fast navigation in the viewer
    combats_index: dict[int, dict[str, Any]] = {}
    for idx, s in enumerate(steps):
        c_idx = s["combat_index"]
        if c_idx > 0:
            if c_idx not in combats_index:
                cs_full = s.get("combat_state_full") or {}
                combats_index[c_idx] = {
                    "combat_index": c_idx,
                    "encounter_id": cs_full.get("encounter_id") or "UNKNOWN_ENCOUNTER",
                    "start_step_pos": idx,
                    "end_step_pos": idx,
                    "step_count": 0,
                    "max_round": 1,
                    "lean_exact_steps": 0,
                    "lean_residual_steps": 0,
                }
            ci = combats_index[c_idx]
            ci["end_step_pos"] = idx
            ci["step_count"] += 1
            if s["combat_state_full"]:
                ci["max_round"] = max(ci["max_round"], s["combat_state_full"].get("round_number", 1))
                if ci["encounter_id"] == "UNKNOWN_ENCOUNTER" and s["combat_state_full"].get("encounter_id"):
                    ci["encounter_id"] = s["combat_state_full"]["encounter_id"]
            if s["compression_mode"] == "lean_exact":
                ci["lean_exact_steps"] += 1
            elif s["compression_mode"] == "lean_residual":
                ci["lean_residual_steps"] += 1

    return {
        "source_file": ndjson_path.name,
        "version_metadata": version_metadata,
        "metrics": {
            "recording_bytes": ndjson_path.stat().st_size,
            "total_events": len(steps),
            "combat_count": len(combats_index),
            "raw_file_bytes": raw_file_bytes,
            "raw_run_state_bytes": raw_run_state_bytes,
            "raw_combat_state_bytes": raw_combat_state_bytes,
            "compressed_combat_delta_bytes": compressed_state_bytes,
            "slim_json_bytes": slim_json_bytes,
            "slim_gzip_bytes": slim_gzip_bytes,
            "compression_ratio_slim": round(raw_file_bytes / max(1, slim_json_bytes), 1),
            "compression_ratio_gzip": round(raw_file_bytes / max(1, slim_gzip_bytes), 1),
            "combat_state_reduction_pct": round(
                (1.0 - compressed_state_bytes / max(1, raw_combat_state_bytes)) * 100.0, 2
            ),
            "lean_exact_steps": exact_count,
            "lean_residual_steps": residual_count,
            "keyframe_steps": keyframe_count,
            "lean_exact_step_pct": round(exact_ratio, 1),
            "roundtrip_verified_steps": roundtrip_verified,
            "compile_time_ms": round(elapsed_ms, 1),
        },
        "combats": [combats_index[k] for k in sorted(combats_index)],
        "run_snapshots": run_snapshots,
        "steps": steps,
    }


def _resolve_behavior_meta(entry_id: str | None, catalog: LeanCatalog) -> dict[str, Any] | None:
    if not entry_id:
        return None
    meta = catalog.behavior_inventory.get(entry_id)
    if not meta:
        return None
    res = dict(meta)
    if entry_id in catalog.temporary_powers:
        res["temporary_power_link"] = catalog.temporary_powers[entry_id]
    if res.get("kind") == "Card":
        res["has_on_play"] = entry_id in catalog.modeled_cards
    return res


def summarize_event(
    event_kind: str,
    payload: dict[str, Any],
    norm_cs: dict[str, Any] | None,
    catalog: LeanCatalog,
) -> dict[str, Any]:
    if event_kind == "rng_consumed":
        return {"category": "rng", "detail": payload,
                "label": f"RNG {payload['stream']} · {payload['operation']} ({payload['before']} → {payload['after']})"}
    if event_kind == "combat_history_entry":
        he = payload.get("history_entry") or {}
        etype = he.get("entry_type", "HistoryEntry")
        desc = he.get("description") or etype
        card_entry = None
        model_entry = None
        if "card" in he and isinstance(he["card"], dict):
            card_entry = he["card"].get("entry")
            model_entry = card_entry
        elif "card_play" in he and isinstance(he["card_play"], dict):
            cid = he["card_play"].get("card_id") or ""
            card_entry = cid.split(".")[-1] if cid else None
            model_entry = card_entry
        elif he.get("power_id"):
            model_entry = str(he["power_id"]).split(".")[-1]
        elif (he.get("actor") or {}).get("model_id"):
            model_entry = str(he["actor"]["model_id"]).split(".")[-1]
        return {
            "category": "micro_history",
            "label": f"[{etype.replace('Entry', '')}] {desc}",
            "detail": he,
            "card_entry": card_entry,
            "has_on_play": (card_entry in catalog.modeled_cards) if card_entry else None,
            "behavior_meta": _resolve_behavior_meta(model_entry, catalog),
        }

    if "action" in payload and isinstance(payload["action"], dict):
        act = payload["action"]
        aclass = act.get("action_class", "GameAction")
        aid = act.get("action_id")
        card_id = act.get("card_model_id")
        card_entry = card_id.split(".")[-1] if card_id else None
        target_id = act.get("target_id")
        extra = ""
        if card_entry:
            extra = f" {card_entry}" + (f" -> #{target_id}" if target_id is not None else "")
        elif act.get("destination"):
            d = act["destination"]
            extra = f" -> ({d.get('col')},{d.get('row')})"
        return {
            "category": "action",
            "label": f"{event_kind}: #{aid} {aclass}{extra}",
            "detail": act,
            "card_entry": card_entry,
            "has_on_play": (card_entry in catalog.modeled_cards) if card_entry else None,
            "behavior_meta": _resolve_behavior_meta(card_entry, catalog),
        }

    if event_kind == "checksum_generated":
        ctx = payload.get("context", "")
        cid = payload.get("checksum_id")
        u32 = payload.get("engine_checksum_u32")
        return {
            "category": "checksum",
            "label": f"Checksum #{cid} ({u32}): {ctx}",
            "detail": {
                "checksum_id": cid,
                "engine_checksum_u32": u32,
                "context": ctx,
            },
        }

    if event_kind in ("turn_started", "turn_ended", "about_to_switch_to_enemy_turn", "player_ended_turn"):
        rd = norm_cs.get("round_number") if norm_cs else "?"
        side = norm_cs.get("current_side") if norm_cs else "?"
        return {
            "category": "turn_phase",
            "label": f"{event_kind} (Round {rd}, {side})",
            "detail": payload,
        }

    return {
        "category": "run_flow",
        "label": event_kind,
        "detail": payload,
    }


def summarize_queues(aq: dict[str, Any] | None) -> dict[str, Any] | None:
    if not aq:
        return None
    cur = aq.get("currently_running_action") or {}
    return {
        "next_action_id": aq.get("next_action_id"),
        "is_paused": aq.get("executor_is_paused"),
        "is_running": aq.get("executor_is_running"),
        "running_action": cur.get("summary") if cur else None,
        "queues": [
            {
                "owner_id": q.get("owner_id"),
                "is_paused": q.get("is_paused"),
                "cancel_play_card": q.get("is_cancelling_play_card_actions"),
                "cancel_combat": q.get("is_cancelling_combat_actions"),
                "queued": [a.get("summary") for a in (q.get("queued_actions") or [])],
            }
            for q in (aq.get("player_queues") or [])
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Export Python Slim projections (not Lean replay)")
    parser.add_argument("inputs", nargs="+", help="Paths to .full.ndjson or .delta.ndjson.gz recordings")
    parser.add_argument("--out-dir", default=None, help="Optional directory to write .slim.json outputs")
    args = parser.parse_args()

    catalog = LeanCatalog()
    print(
        f"[LeanCatalog] Loaded {len(catalog.cards)} Cards, {len(catalog.relics)} Relics, "
        f"{len(catalog.powers)} Powers ({len(catalog.temporary_powers)} TemporaryPower links), "
        f"{len(catalog.modeled_cards)} Modeled Card Programs, "
        f"{len(catalog.behavior_inventory)} Behavior Inventory Definitions"
    )

    for inp in args.inputs:
        path = Path(inp)
        if not path.exists():
            print(f"Skipping missing file: {path}")
            continue
        res = compress_recording(path, catalog)
        m = res["metrics"]
        print(
            f"\n=== {res['source_file']} ({m['total_events']} events, {m['combat_count']} combats) ===\n"
            f"  Recording on disk      : {m['recording_bytes'] / 1024 / 1024:8.2f} MB\n"
            f"  Raw NDJSON size        : {m['raw_file_bytes'] / 1024 / 1024:8.2f} MB\n"
            f"  Slim JSON size         : {m['slim_json_bytes'] / 1024 / 1024:8.3f} MB  ({m['compression_ratio_slim']}x smaller)\n"
            f"  Slim + Gzip size       : {m['slim_gzip_bytes'] / 1024 / 1024:8.3f} MB  ({m['compression_ratio_gzip']}x smaller)\n"
            f"  Combat State Reduction : {m['combat_state_reduction_pct']}% stripped via Sts2Model Catalog + Predictive Replay\n"
            f"  Python projection hits : {m['lean_exact_steps']} / {m['lean_exact_steps'] + m['lean_residual_steps']} "
            f"({m['lean_exact_step_pct']}% of projected transitions needed no state patch)\n"
            f"  Python residual steps  : {m['lean_residual_steps']}\n"
            f"  Projection verified    : {m['roundtrip_verified_steps']} steps (0 mismatches)"
        )
        if args.out_dir:
            out_dir = Path(args.out_dir)
            out_dir.mkdir(parents=True, exist_ok=True)
            slim_doc = build_slim_doc(res["source_file"], res["run_snapshots"], res["steps"], res["version_metadata"])
            slim_bytes = json.dumps(slim_doc, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            base = path.name.removesuffix(DELTA_SUFFIX).removesuffix(".full.ndjson").removesuffix(".ndjson")
            out_file = out_dir / f"{base}.slim.json"
            out_file.write_bytes(slim_bytes)
            out_gz = out_dir / f"{base}.slim.json.gz"
            out_gz.write_bytes(gzip.compress(slim_bytes))
            print(f"  Wrote Slim JSON to : {out_file} ({len(slim_bytes)} bytes)")
            print(f"  Wrote Slim + Gzip  : {out_gz} ({out_gz.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
