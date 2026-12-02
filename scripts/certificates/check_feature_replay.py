#!/usr/bin/env python3
"""Check selected generated shards in one ordinary Lake build graph."""
from pathlib import Path
import argparse
import os

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--last', type=int)
    parser.add_argument('--kind', choices=['checks', 'replay', 'active'], default='checks')
    args = parser.parse_args()
    prefix = {'checks': 'CertificateFeatureChecks', 'replay': 'CertificateFeatureReplay',
              'active': 'CertificateActiveSets'}[args.kind]
    files = sorted((ROOT / 'Frankl' / prefix).glob('Part*.lean'))
    parts = [p.stem for p in files if int(p.stem[4:]) >= args.first
             and (args.last is None or int(p.stem[4:]) < args.last)]
    if not parts:
        parser.error('selection contains no generated shards')
    targets = [f'Frankl.{prefix}.{part}' for part in parts]
    print(f'Checking {len(targets)} {prefix} shards', flush=True)
    os.chdir(ROOT)
    os.execvpe('lake', ['lake', 'build', *targets], {**os.environ, 'LEAN_NUM_THREADS': '1'})


if __name__ == '__main__':
    main()
