from pathlib import Path
import json
r=Path(__file__).resolve().parent
rows=json.loads((r/'results-paired.json').read_text())
s='''Shared and skipped JSON fields — native ARM64 versus Rosetta

Apple M2 Max, 32 GiB RAM, macOS 26.5.1, Futhark 0.29.1.
Paired battery-powered rerun, 30 November 2026. Each architecture pair
runs back-to-back in deterministic shuffled order. One warm-up and three
measured fresh processes per variant/backend/architecture; no overlapping
builds or tests. Both targets use -O3 -std=c99, with -pthread for multicore.
All ten generated C files are identical across architecture builds.
Executable architectures were verified with lipo. Power readings are saved
in power-paired.json; caffeinate prevents idle sleep, and a timer consistency
check rejects a batch interrupted by system sleep.

Input: 100,000,016 bytes, 1,220,400 records, id and score plus four unused
signed-integer fields aux01..aux04. Query: sum(score) where id=5.
Every result is checked against 200054.45 within 1e-4. Eighty small contract
checks precede timing (40 per architecture). Three measured samples per row;
SD is sample standard deviation. Query seconds use Futhark -t; wall seconds
include startup and I/O. Peak RSS is the maximum across measured processes.

separate_int: four separate int_try i64 parsers.
shared_int: one int_try i64 parser shared using Record.Fields / SuccMany.
separate_skip: four separate skip_int syntax validators.
shared_skip: one shared skip_int syntax validator.
succskip: four SuccSkip fields, without extra parser state or output slots.

Contracts differ: int_try checks representability (and accepts leading zeros);
skip_int checks strict JSON-integer syntax without representability checks;
SuccSkip does not validate ignored values. The input satisfies all contracts.
Flat-record structure and schema collision checks remain. Neither SuccSkip
nor MakeSkipOthers skips arbitrary nested JSON or delimiter-containing strings.
MakeSkipOthers is tested separately and is not a timing variant in this table.

Arch    Variant        Backend Query s +/- SD      Wall s +/- SD       Peak RSS MiB
'''
for x in rows:
 s+=f"{x['architecture']:7} {x['variant']:14} {x['config']:7} {x['kernel_mean']:.4f} +/- {x['kernel_sd']:.4f}  {x['wall_mean']:.4f} +/- {x['wall_sd']:.4f}  {x['peak_rss']/2**20:.1f}\n"
s+='\nNative speedup versus matched Rosetta query time:\nVariant        Backend Rosetta s  ARM64 s    Speedup\n'
for x in rows:
 if x['architecture']!='arm64':continue
 b=next(y for y in rows if y['architecture']=='x86_64' and y['variant']==x['variant'] and y['config']==x['config'])
 s+=f"{x['variant']:14} {x['config']:7} {b['kernel_mean']:10.4f} {x['kernel_mean']:10.4f} {b['kernel_mean']/x['kernel_mean']:7.2f}x\n"
s+='''
Reproduction: generate input with generate.py (MLKit), build each target with
build.py --arch arm64 / --arch x86_64, preserving binaries in separate folders.
Then run:
  caffeinate -i python3 measure-paired.py --arm64-dir DIR --x86-dir DIR
  python3 report.py

results-paired.json retains every measured sample. results-rosetta.json and
environment-rosetta.json preserve the historical AC-powered Rosetta batch;
those historical results are not used as the denominator in this comparison.
'''
(r/'notes.txt').write_text(s)
