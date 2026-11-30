"""Run smlpkg sync once, then generate the common input using MLKit only."""
from pathlib import Path
import subprocess,struct,shutil,json,re,os
r=Path(__file__).resolve().parent;os.chdir(r)
subprocess.run(['mlkit','-o','gen_json.exe','gen_json.mlb'],check=True)
p=subprocess.run(['./gen_json.exe','--fields','6','--mb','100','-o','input.json'],capture_output=True,check=True)
raw=r/'input.json';size=raw.stat().st_size
with raw.open('rb') as src,(r/'input.in').open('wb') as dst:
 dst.write(b'b\x02\x01  u8'+struct.pack('<q',size));shutil.copyfileobj(src,dst)
meta=json.loads((r/'metadata.json').read_text());meta.update(input='input.in',bytes=size,
 records=int(re.search(r'records=(\d+)',p.stderr.decode())[1]),
 expected=float(re.search(r'expected_sum_id_5=([-\d.]+)',p.stderr.decode())[1]))
(r/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n');print(p.stderr.decode(),end='')
