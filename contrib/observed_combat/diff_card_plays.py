"""Compare recorded single-player PlayCardAction boundaries with independent Lean steps."""

import argparse
import json
import subprocess
import sys
from collections import Counter
from itertools import count
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKER = Path(__file__).with_name('CardStep.lean').resolve()
PILES = ('Hand', 'Draw', 'Discard', 'Exhaust', 'Play')
STREAMS = {name: name[0].lower() + name[1:] + 'Rng' for name in (
    'Shuffle', 'MonsterAi', 'CombatCardSelection', 'CombatCardGeneration',
    'CombatEnergyCosts', 'CombatOrbs', 'CombatPotionGeneration', 'Niche')}
STREAMS['CombatTargets'] = 'rng'
WORDS = ('counter', 's0', 's1', 's2', 's3')


class Unsupported(Exception):
    """Valid observation outside the ordinary, uninterrupted solo play subset."""


def plays(lines):
    # Never pair by adjacency: enqueues and history events can interleave a play.
    pending = {}
    for line_no, line in enumerate(lines, 1):
        row = json.loads(line)
        if not isinstance(row, dict) or row.get('schema') != 'sts2_ideal.full_recorder.v1':
            raise ValueError(f'line {line_no}: expected full_recorder.v1, not a slim or replay trace')
        kind = row['event_kind']
        if kind not in ('action_before_execute', 'action_after_execute', 'action_cancelled',
                        'action_paused_for_player_choice'):
            continue
        action = row['payload']['action']
        if not isinstance(action, dict):
            raise ValueError(f'line {line_no}: missing action details')
        if action['action_class'] != 'PlayCardAction':
            continue
        key = row['session_id'], row['combat_index'], action['action_id']
        if key[2] is None:
            raise ValueError(f'line {line_no}: missing action ID')
        if kind == 'action_before_execute':
            if key in pending:
                raise ValueError(f'line {line_no}: duplicate play start')
            pending[key] = (row, False)
        elif kind == 'action_paused_for_player_choice':
            if key in pending:
                pending[key] = pending[key][0], True
        elif kind == 'action_after_execute' or key in pending:
            before, paused = pending.pop(key, (None, False))
            yield before, row, paused
    for before, paused in pending.values():
        yield before, None, paused


def entry(model, category):
    if not isinstance(model, str):
        raise ValueError(f'missing {category} id')
    prefix, sep, name = model.partition('.')
    if prefix != category or not sep or not name:
        raise ValueError(f'invalid {category} id: {model}')
    return name


def card(c, deck=False):
    cost = c['energy_cost']
    if (cost['has_local_modifiers'] or c['star_cost']['temporary_star_costs'] or
            c.get('enchantment') or c.get('affliction') or c['has_single_turn_retain'] or
            c['has_single_turn_sly'] or c['is_dupe'] or c['exhaust_on_next_play']):
        raise Unsupported(f"modified card {c['id']}")
    return dict(instanceId=c['index' if deck else 'combat_card_index'],
                modelEntry=entry(c['id'], 'CARD'), upgradeLevel=c['current_upgrade_level'],
                baseCost=cost['base'], costsX=cost['costs_x'], baseReplayCount=c['base_replay_count'],
                extraReplayThisTurn=c['extra_replay_this_turn'])


def creature(c, ids):
    player = c['is_player']
    if c['is_pet'] or not c['is_hittable'] or c['is_secondary_enemy']:
        raise Unsupported('pet, untargetable or secondary creature')
    category = 'CHARACTER' if player else 'MONSTER'
    obj = dict(id=c['combat_id'], side=c['side'].lower(), modelCategory=category,
               modelEntry=entry(c['model_id'], category), currentHp=c['current_hp'],
               maxHp=c['max_hp'], block=c['block'], powers=[])
    if player:
        obj['playerId'] = int(c['player_net_id'])
    else:
        monster = c['monster']
        machine = monster['move_state_machine']
        obj.update(monsterMoveId=machine['current_state_id'], monsterStateLog=machine['state_log'],
                   monsterNextMoveId=monster['next_move']['id'], monsterSlotName=c['slot_name'] or '',
                   monsterIntendsToAttack=monster['intends_to_attack'],
                   monsterSpawnedThisTurn=monster['spawned_this_turn'])
    for power in c['powers']:
        if power['owner_combat_id'] != c['combat_id']:
            raise ValueError('wrong power owner')
        obj['powers'].append(dict(instanceId=next(ids), modelEntry=entry(power['id'], 'POWER'),
                                  amount=power['amount'], powerType=power['type'].lower(),
                                  stackType=power['stack_type'].lower(), allowNegative=power['allow_negative'],
                                  applierId=power['applier_combat_id'], targetId=power['target_combat_id']))
    return obj


def streams(run):
    rngs = run['run_rng_set']['rngs']
    result = {}
    for name, wire in STREAMS.items():
        rng = rngs[name]
        if type(rng['counter']) is not int or rng['counter'] < 0 or any(
                not isinstance(rng[k], str) or not rng[k].isdecimal() or int(rng[k]) >= 2**64
                for k in WORDS[1:]):
            raise ValueError(f'invalid {name} RNG state')
        result[wire] = {k: rng[k] for k in WORDS}
    return result


def request(before):
    """Only this object crosses the Lean process boundary. No post-action observations."""
    action = before['payload']['action']
    snapshot = before['state_snapshot']
    combat, run = snapshot['combat_state'], snapshot['run_state']
    if len(combat['players']) != 1 or len(run['players']) != 1:
        raise Unsupported('requires solo combat')
    if run['game_mode'] != 'Standard' or run['is_custom_game'] or combat['dominion_id'] is not None:
        raise Unsupported('requires standard run')
    p, owner = combat['players'][0], run['players'][0]
    if not (p['player_net_id'] == owner['net_id'] == action['owner_id'] and
            p['character_id'] == owner['character_id']):
        raise ValueError('inconsistent actor')
    if (combat['current_side'] != 'Player' or p['phase'] != 'Play' or not combat['is_in_progress'] or
            combat['is_ending'] or p['piles']['Play'] or p['orb_queue']['orbs'] or p['pets'] or
            combat['escaped_creatures'] or not owner['is_active_for_hooks']):
        raise Unsupported('not an ordinary solo play boundary')
    pid = int(p['player_net_id'])
    player = dict(playerId=pid, creatureId=p['creature_combat_id'], energy=p['energy'],
                  characterEntry=entry(p['character_id'], 'CHARACTER'), turnNumber=p['turn_number'],
                  baseMaxEnergy=p['max_energy'], stars=p['stars'], relics=[],
                  deck=[card(c, True) for c in owner['master_deck']],
                  arrows=[dict(status=a['status'].lower(), destroyAfterImpaled=a['destroy_after_impaled'])
                          for a in p['arrows']],
                  potions=[dict(modelEntry=entry(t['id'], 'POTION')) if t['has_potion'] else {}
                           for t in owner['potion_slots']])
    for r in owner['relics']:
        if r['status'] != 'Normal' or r['is_used_up'] or r['is_wax'] or r['is_melted'] or r['stack_count'] != 1:
            raise Unsupported(f"stateful relic {r['id']}")
        player['relics'].append(dict(modelEntry=entry(r['id'], 'RELIC'), rarity=r['rarity'].lower(),
                                     counter=r['display_amount'] if r['show_counter'] else -1))
    for pile in PILES[:-1]:
        player[pile.lower()] = [card(c) for c in p['piles'][pile]]
    indices = [c['combat_card_index'] for pile in PILES for c in p['piles'][pile]]
    if any(type(i) is not int or i < 0 for i in indices) or len(indices) != len(set(indices)):
        raise ValueError('missing or duplicate combat card index')
    played = action['combat_card_index']
    if not any(c['combat_card_index'] == played and c['id'] == action['card_model_id']
               for c in p['piles']['Hand']):
        raise ValueError('played instance not in hand')
    ids = count(max(indices) + 1)
    creatures = [creature(c, ids) for c in combat['creatures']]
    allies = [c for c in creatures if c['side'] == 'player']
    enemies = [c for c in creatures if c['side'] == 'enemy']
    if (len({c['id'] for c in creatures}) != len(creatures) or len(allies) != 1 or
            len(enemies) + 1 != len(creatures) or allies[0]['id'] != player['creatureId'] or
            allies[0]['playerId'] != pid or allies[0]['modelEntry'] != player['characterEntry']):
        raise ValueError('inconsistent combatants')
    target = action['target_id']
    if target is not None and not any(c['id'] == target for c in creatures):
        raise ValueError('unknown target')
    state = dict(combatId=int(combat['combat_id']), roundNumber=combat['round_number'],
                 ascensionLevel=run['ascension_level'], nextInstanceId=next(ids), players=[player],
                 allies=allies, enemies=enemies, **streams(run))
    return dict(state=state, cardId=played, targetId=target, gold=owner['gold'],
                orbCapacity=p['orb_queue']['capacity'], totalFloors=run['total_floor'],
                room=run['room_stack'][-1]['room_type'].lower())


def observed(after):
    snapshot = after['state_snapshot']
    combat = snapshot['combat_state']
    p, = combat['players']
    result = dict(energy=p['energy'], stars=p['stars'])
    for pile in PILES:
        result[pile.lower()] = [[c['combat_card_index'], entry(c['id'], 'CARD'), c['current_upgrade_level']]
                                for c in p['piles'][pile]]
    result['creatures'] = {str(c['combat_id']): dict(model=c['model_id'], hp=c['current_hp'],
        maxHp=c['max_hp'], block=c['block'], powers=[[entry(v['id'], 'POWER'), v['amount']] for v in c['powers']])
        for c in combat['creatures']}
    if len(result['creatures']) != len(combat['creatures']):
        raise ValueError('duplicate creature ID')
    result['rng'] = streams(snapshot['run_state'])
    return result


def differences(native, lean, path=''):
    if isinstance(native, dict) and isinstance(lean, dict):
        for key in sorted(native.keys() | lean.keys()):
            child = f'{path}.{key}' if path else key
            if key not in native or key not in lean:
                yield dict(field=child, native=native.get(key), lean=lean.get(key))
            else:
                yield from differences(native[key], lean[key], child)
    elif isinstance(native, list) and isinstance(lean, list):
        if len(native) != len(lean):
            yield dict(field=f'{path}.length', native=len(native), lean=len(lean))
        for i, (a, b) in enumerate(zip(native, lean)):
            yield from differences(a, b, f'{path}[{i}]')
    elif type(native) is not type(lean) or native != lean:
        yield dict(field=path, native=native, lean=lean)


def compare(worker, before, after, paused):
    row = before or after
    action = row['payload']['action']
    report = dict(combat=row['combat_index'], action=action['action_id'], seq=row['seq'],
                  card=action.get('card_model_id'))
    try:
        if before is None or after is None:
            raise ValueError('missing action boundary')
        end = after['payload']['action']
        if paused or after['event_kind'] == 'action_cancelled' or end['state'] != 'Finished':
            raise Unsupported('interrupted or cancelled action')
        if before['seq'] >= after['seq'] or any(action[k] != end[k] for k in
                ('owner_id', 'combat_card_index', 'card_model_id', 'target_id')):
            raise ValueError('inconsistent action boundaries')
        step = request(before)
        native = observed(after)
        final = after['state_snapshot']['combat_state']
        if (int(final['combat_id']) != step['state']['combatId'] or
                final['players'][0]['player_net_id'] != action['owner_id']):
            raise ValueError('post-action combat or player changed')
    except Unsupported as exc:
        return dict(report, status='unsupported', reason=str(exc))
    except (KeyError, ValueError, TypeError, IndexError, AttributeError) as exc:
        return dict(report, status='incomplete', reason=str(exc))
    print(json.dumps(step), file=worker.stdin, flush=True)
    line = worker.stdout.readline()
    if not line:
        raise RuntimeError('Lean worker closed before returning a prediction')
    try:
        response = json.loads(line)
    except json.JSONDecodeError as e:
        raise RuntimeError(f'unexpected Lean output: {line.strip()}') from e
    if 'error' in response:
        return dict(report, status=response['status'], reason=response['error'])
    delta = list(differences(native, response['prediction']))
    return dict(report, status='mismatch' if delta else 'match', differences=delta)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('recordings', nargs='+', type=Path)
    parser.add_argument('--limit', type=int, help='first N plays per file, including unsupported plays')
    args = parser.parse_args()
    if args.limit is not None and args.limit < 1:
        parser.error('--limit must be positive')
    totals = Counter()
    with subprocess.Popen(['lake', 'env', 'lean', '--run', str(WORKER)], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as worker:
        for path in args.recordings:
            with path.open(encoding='utf-8') as f:
                found = False
                for i, pair in enumerate(plays(f), 1):
                    found = True
                    report = compare(worker, *pair)
                    totals[report['status']] += 1
                    print(json.dumps(dict(file=path.name, **report), ensure_ascii=False))
                    if i == args.limit:
                        break
                if not found:
                    totals['incomplete'] += 1
                    print(json.dumps(dict(file=path.name, status='incomplete', reason='no card plays')))
        worker.stdin.close()
        if worker.wait():
            raise RuntimeError('Lean worker failed')
    print(json.dumps(dict(summary=totals, compared=totals['match'] + totals['mismatch'])))
    if totals['mismatch'] or totals['rejected']:
        return 1
    return 2 if totals['incomplete'] or totals['unsupported'] else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
        print(f'card diff: {error}', file=sys.stderr)
        sys.exit(2)
