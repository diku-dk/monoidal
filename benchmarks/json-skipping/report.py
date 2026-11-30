from pathlib import Path
import json
r=Path(__file__).resolve().parent;rows=json.loads((r/'results.json').read_text())
s='''Shared and skipped JSON fields — 30 November 2026

Input: the same 100,000,016-byte compact JSON array in all runs, with
1,220,400 records. Query: sum score where id=5; expected 200054.45.
Four extra signed-integer fields aux01..aux04 are not returned by the query.
Their five-character keys and bounded values match the earlier field-scaling
experiment. All input values are accepted by all five variants.

Variants:
separate_int: four ordinary fields, each using int_try i64.
shared_int: one Record.Fields group using int_try i64 for all four keys.
separate_skip: four ordinary fields, each using skip_int.
shared_skip: one Record.Fields group using skip_int for all four keys.
succskip: four Record.SuccSkip fields; no extra parser state or output slots.

Contracts differ: int_try checks representability (and allows leading zeros);
skip_int validates strict JSON-integer syntax without range/length checks;
SuccSkip does not validate the ignored value. Forty small tests check these
intentional differences on both backends before timing. Structural record
checks and schema-key collision checks remain in force for every variant.
No parser accepts arbitrary nested JSON in this experiment.

Apple M2 Max, 32 GiB RAM, macOS 26.5.1, AC power, Futhark 0.29.1.
Futhark and all generated executables are native ARM64. Binaries were built
with -O3 -std=c99 -arch arm64 and their architecture verified with lipo.
All ten generated C files are byte-identical to those in the Rosetta batch.
Sleep prevention: caffeinate -i. Rosetta measurements below are the earlier
same-day AC-powered batch, retained for comparison; all runs use 0.29.1.
One warm-up and five measured fresh processes per variant/configuration,
with deterministic shuffled variant order each round. No compilation or
other test jobs overlap timing. Every large result is checked within 1e-4
of the exact integer-cent reference. Query time is reported by Futhark -t;
wall time includes process startup and input/output. RSS is the maximum
across the five measured runs. SD is the sample standard deviation.

Variant        Backend Query s +/- SD      Wall s +/- SD       Peak RSS MiB
'''
for x in rows:s+=f"{x['variant']:14} {x['config']:7} {x['kernel_mean']:.4f} +/- {x['kernel_sd']:.4f}  {x['wall_mean']:.4f} +/- {x['wall_sd']:.4f}  {x['peak_rss']/2**20:.1f}\n"
old=json.loads((r/'results-rosetta.json').read_text())
s+='\nNative ARM64 compared with the earlier Rosetta batch (query seconds):\nVariant        Backend Rosetta     ARM64       Speedup\n'
for x in rows:
 b=next(y for y in old if y['variant']==x['variant'] and y['config']==x['config'])
 s+=f"{x['variant']:14} {x['config']:7} {b['kernel_mean']:10.4f} {x['kernel_mean']:10.4f} {b['kernel_mean']/x['kernel_mean']:7.2f}x\n"
s+='''
Reproduction, from this directory:
  smlpkg sync
  caffeinate -i python3 generate.py
  caffeinate -i python3 build.py --arch arm64
  caffeinate -i python3 measure.py
  python3 report.py

The generator is Standard ML compiled with MLKit, using pinned sml-json
and sml-random dependencies. Large inputs, executables, generated C, and
SML build products are ignored by Git. Library versions and source hashes
are recorded in environment.json. results.json retains all measured samples.
'''
(r/'notes.txt').write_text(s)
