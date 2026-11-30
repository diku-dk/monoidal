from pathlib import Path
import subprocess,json,time,os
r=Path(__file__).resolve().parent;os.chdir(r)
rows=[]
for v in json.loads((r/'metadata.json').read_text())['variants']:
 for backend in ['c','multicore']:
  start=time.perf_counter()
  with (r/f'{v}-{backend}.log').open('w') as log:
   subprocess.run(['futhark',backend,'-v','--Werror','-o',f'{v}-{backend}',f'{v}.fut'],stdout=log,stderr=subprocess.STDOUT,timeout=600,check=True)
  rows.append({'variant':v,'backend':backend,'seconds':time.perf_counter()-start})
  (r/'build-times.json').write_text(json.dumps(rows,indent=2));print(rows[-1],flush=True)
