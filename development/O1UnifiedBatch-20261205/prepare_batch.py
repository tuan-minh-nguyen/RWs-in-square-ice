#!/usr/bin/env python3
"""Stage the new development modules and a separate all-candidate checker.
No production file or production audit registry is edited.
"""
from pathlib import Path
import argparse
import re
import shutil

HERE = Path(__file__).resolve().parent
BATCH = 'O1UnifiedBatch-20261205'
START = 'private def cum {α : Type*}'
END = '/-- Finite common carrier for two adapted boundary conditions. -/'

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('checkout', type=Path)
    args = p.parse_args()
    repo = args.checkout.resolve()
    checker = repo / 'scripts/check_o1_development_batch.py'
    original = checker.read_text()
    marker = '    "O1ActualFiniteSourceCoupling-20261205",'
    if original.count(marker) != 1 or original.count('EXPECTED = 35') != 1:
        raise SystemExit('Unexpected checker version; inspect the current main before staging.')
    source = (repo / 'SquareIce/Probability/RaySpinkaPlanarFKG.lean').read_text()
    if source.count(START) != 1 or source.count(END) != 1:
        raise SystemExit('Quantile proof markers changed; inspect the current main.')
    block = source[source.index(START):source.index(END)]
    if block.count('private theorem exists_integer_quantile_coupling') != 1:
        raise SystemExit('Unexpected quantile declaration.')
    # The extracted proof has one nested anonymous section.  Close it before
    # closing the outer anonymous section and the new namespace.
    if block.count('noncomputable section') != 1 or re.search(r'^end\b',block,re.M):
        raise SystemExit('Unexpected section layout in quantile proof.')
    dest = repo / 'development' / BATCH
    if dest.exists():
        raise SystemExit(f'{dest} already exists; refusing to overwrite.')
    shutil.copytree(HERE / 'SquareIce', dest / 'SquareIce')
    wrapper = (HERE / 'patches/public_quantile.lean.inc').read_text()
    out = dest / 'SquareIce/Probability/RaySpinkaObservationQuantile.lean'
    out.write_text('import SquareIce.Probability.RaySpinkaPlanarFKG\n\n'
        'set_option warningAsError true\nset_option maxHeartbeats 1600000\n\n'
        'open scoped BigOperators ENNReal\nopen MeasureTheory ProbabilityTheory\n'
        'namespace SquareIce.RaySpinka.ExactAbsoluteObservation\n'
        'noncomputable section\nlocal instance (p : Prop) : Decidable p := Classical.propDecidable p\n\n'
        + block + '\n' + wrapper + '\nend\nend\nend SquareIce.RaySpinka.ExactAbsoluteObservation\n')
    updated = original.replace(marker, marker + '\n    "' + BATCH + '",').replace('EXPECTED = 35','EXPECTED = 49')
    (repo / 'scripts/check_o1_unified_batch.py').write_text(updated)
    for name in ('README.md','COUPLING_REPAIR.md','finite-checks.log','exterior-checks.log','check_finite.py','check_exterior.py'):
        shutil.copyfile(HERE / name, dest / name)
    print('Staged', len(list((dest/'SquareIce').rglob('*.lean'))), 'new candidates; all-batch inventory: 49.')
    print('No Lean elaboration was performed.')

if __name__ == '__main__': main()
