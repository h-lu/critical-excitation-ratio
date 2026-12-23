"""Run all certificates without using any saved output as an input.

Example: python3 checks/four/replay.py --save fresh-results
The default (no --save) only prints to stdout. --quick omits BOTH whole
gain-space covers and is never a certificate for the full result.
"""
from pathlib import Path
from argparse import ArgumentParser
from collections import Counter
import base64
import json
import os
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
SCRIPTS = ('base', 'cap', 'switches', 'blocks', 'local', 'tail',
           'audit', 'resegment', 'reblock', 'cover', 'second')


def inspect_partitions():
    specs = {'cone':[0], 'bounded':[0,3,6,10], 'fast':[0,8,16,24,40,80,160]}
    keys = [kind+'-'+str(t) for kind, starts in specs.items() for t in starts]
    trees = json.loads((HERE/'partition.json').read_text(encoding='utf8'))
    assert set(trees) == set(keys)
    n, leaves = Counter(), Counter()
    for key in keys:
        data = zlib.decompress(base64.b64decode(trees[key],validate=True))
        slots = 1
        kind = key.split('-')[0]
        for b in data:
            assert slots > 0
            n[kind] += 1
            if 32 <= b <= 35:
                slots += 1
            else:
                assert 0 < b < 32
                slots -= 1
                leaves[kind] += 1
        assert slots == 0
    assert n == dict(cone=21129, bounded=367074, fast=153787)
    assert sum(leaves.values()) == 271001
    print('Proposal trees decoded:',sum(n.values()),'nodes,',
          sum(leaves.values()),'original leaves,',len(keys),'roots.',flush=True)


def main():
    if not __debug__:
        raise SystemExit('Assertions are mandatory. Remove -O and PYTHONOPTIMIZE.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--quick',action='store_true')
    parser.add_argument('--save',type=Path,help='an unused directory to receive fresh logs')
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(parents=True, exist_ok=False)
    inspect_partitions()
    env = dict(os.environ)
    env.pop('PYTHONOPTIMIZE',None)
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    for name in SCRIPTS:
        if args.quick and name in ('cover','second'):
            continue
        print('Checking',name,flush=True)
        run = subprocess.run([sys.executable,'-B',str(HERE/(name+'.py'))],
                             check=True, stdout=subprocess.PIPE,env=env)
        out = run.stdout.decode('utf8')
        assert 'PASS' in out
        if name=='cover':
            assert out.count('PASS') == 12
        if name=='second':
            assert out.count('certified subboxes') == 12 and 'ALL regions' in out
        if args.save:
            filename = ('root' if name=='base' else name)+'.txt'
            (args.save/filename).write_bytes(run.stdout)
        print(out,end='',flush=True)
    if args.quick:
        print('PARTIAL CHECK ONLY. Gain-space exclusions have not run.')
    else:
        print('PASS full replay including the two entire gain covers.')


if __name__=='__main__':
    main()

