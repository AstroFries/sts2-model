"""Exercise the CLI on the first ordinary play of a local full_recorder.v1 recording."""

import argparse
import json
import subprocess
import sys
import tempfile
from copy import deepcopy
from pathlib import Path

from diff_card_plays import ROOT, plays


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('recording', type=Path)
    args = parser.parse_args()
    with args.recording.open(encoding='utf-8') as source:
        before, after, paused = next(plays(source))
    if not before or not after or paused:
        raise ValueError('expected an uninterrupted first play')

    scratch = ROOT / '.agent_works'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        def case(name, *rows):
            path = Path(tmp) / name
            path.write_text(''.join(json.dumps(row) + '\n' for row in rows), encoding='utf-8')
            return path

        changed = deepcopy(after)
        player = changed['state_snapshot']['combat_state']['players'][0]
        energy = player['energy']
        player['energy'] += 1
        missing = deepcopy(before)
        del missing['state_snapshot']['run_state']['run_rng_set']['rngs']['Shuffle']
        other = deepcopy(after)
        other['combat_index'] += 1
        files = [case('native', before, after), case('changed', before, changed),
                 case('partial', missing, after), case('split', before, other)]
        cmd = [sys.executable, str(Path(__file__).with_name('diff_card_plays.py')), *files]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
        reports = [json.loads(line) for line in result.stdout.splitlines()]
        if result.returncode != 1 or not reports:
            raise SystemExit(f'expected a detected mismatch, got {result.returncode}: {reports}')
        expected = [{'field': 'energy', 'native': energy + 1, 'lean': energy}]
        if ([r['status'] for r in reports[:-1]] != ['match', 'mismatch', 'incomplete', 'incomplete', 'incomplete'] or
                reports[1]['differences'] != expected or reports[-1]['compared'] != 2):
            raise SystemExit(f'unexpected card diff: {reports}')
        print('PASS: real play, changed energy, missing RNG, distinct combat boundaries')


if __name__ == '__main__':
    main()
