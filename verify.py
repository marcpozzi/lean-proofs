"""Rebuild the library and reject missing or unexpected axiom reports."""
from pathlib import Path
import csv
import re
import subprocess

ROOT = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
with (ROOT / 'Theorems.tsv').open(encoding='utf-8') as data:
    rows = list(csv.DictReader(data, delimiter='\t'))
names = [r['declaration'] for r in rows]
if not names or len(set(names)) != len(names):
    raise SystemExit('Missing index or duplicate declaration')
for row in rows:
    if not (ROOT / row['source']).is_file():
        raise SystemExit('Missing ' + row['source'])
audit = 'import MathDiscovery\n\n' + ''.join('#print axioms ' + n + '\n' for n in names)
if audit != (ROOT / 'Audit.lean').read_text(encoding='utf-8'):
    raise SystemExit('Audit.lean and Theorems.tsv differ')
subprocess.run(['lake', 'build', 'MathDiscovery'], cwd=ROOT, check=True)
run = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=ROOT,
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
if run.returncode:
    raise SystemExit(run.stdout)
results = {}
for name, used in re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", run.stdout):
    axioms = {item.strip() for item in used.split(',') if item.strip()}
    if name in results or axioms - allowed:
        raise SystemExit(f'Check failed for {name}: {sorted(axioms)}')
    results[name] = axioms
if set(names) != results.keys():
    raise SystemExit(f'Unexpected or missing reports: {sorted(set(names) ^ results.keys())[:10]}')
print(f'Checked all {len(names)} declarations against the axiom allowlist.')
