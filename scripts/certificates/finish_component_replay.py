#!/usr/bin/env python3
"""Add bounded-size dispatches to generated component replay proofs."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

def main():
    chunk=32
    folder=ROOT/'Frankl/CertificateFeatureReplay'
    parts=(13167+chunk-1)//chunk
    for part in range(parts):
        first=part*chunk;last=min(13167,first+chunk)
        path=folder/f'Part{part:03}.lean'
        src=path.read_text()
        if f'theorem replayPart{part}' in src:
            continue
        src=src.replace('import Frankl.FeatureComponents\nimport Frankl.CertificateFeatureLift',
                        'import Frankl.CertificateFeatureReplayBase')
        src=src.removesuffix('end Frankl.CertificateFeature\n')
        src+=f'\ntheorem replayPart{part} : CoversIndices AtomReplayed {first} {last} := by\n'
        src+=f'  refine coversIndices_of_fin (P := AtomReplayed) {first} {last-first} ?_\n  intro i\n  fin_cases i\n'
        for atom in range(first,last):
            src+=f'  · intro h\n    exact atomReplay{atom}\n'
        path.write_text(src+'end Frankl.CertificateFeature\n')
    header=['import Frankl.CertificateFeatureReplay.Part206',
            'import Frankl.CertificateFeatureReplay.Part207',
            f'import Frankl.CertificateFeatureReplay.Part{parts-2:03}',
            f'import Frankl.CertificateFeatureReplay.Part{parts-1:03}',
            'import Frankl.AtomReduction','namespace Frankl.CertificateFeature']
    # Balanced joins keep the final dispatch term shallow.
    def join(first,last):
        if last-first==1:return f'replayPart{first}'
        middle=(first+last)//2
        return f'(coversIndices_join {join(first,middle)} {join(middle,last)})'
    header += [f'theorem atoms_replayed : CoversIndices AtomReplayed 0 featureAtomCount :=\n  {join(0,parts)}',
               'theorem atom_feature_bounds : AtomFeatureBounds := by',
               '  intro a', '  exact atoms_replayed a.val (Nat.zero_le _) a.isLt a.isLt',
               'end Frankl.CertificateFeature']
    (ROOT/'Frankl/CertificateFeatureReplay.lean').write_text('\n'.join(header)+'\n')

if __name__=='__main__':main()
