"""Build the benchmark, explicitly targeting native Apple Silicon on macOS."""
from pathlib import Path
import subprocess,json,time,os,argparse,platform,shutil
parser=argparse.ArgumentParser()
parser.add_argument('--arch',choices=['native','arm64','x86_64'],default='native',help='macOS target architecture (default: native hardware)')
args=parser.parse_args()
r=Path(__file__).resolve().parent;os.chdir(r)
arch=None
if platform.system()=='Darwin':
 if args.arch=='native':
  silicon=subprocess.run(['/usr/sbin/sysctl','-n','hw.optional.arm64'],capture_output=True,text=True)
  arch='arm64' if silicon.returncode==0 and silicon.stdout.strip()=='1' else platform.machine()
 else:arch=args.arch
elif args.arch!='native':parser.error('--arch cross-compilation is supported only on macOS')
env=os.environ.copy();env['CFLAGS']='-O3 -std=c99'+(f' -arch {arch}' if arch else '')
compiler=shutil.which('futhark');version=subprocess.check_output([compiler,'--version'],text=True)
rows=[]
for v in json.loads((r/'metadata.json').read_text())['variants']:
 for backend in ['c','multicore']:
  start=time.perf_counter();binary=r/f'{v}-{backend}'
  with (r/f'{v}-{backend}.log').open('w') as log:
   subprocess.run([compiler,backend,'-v','--Werror','-o',str(binary),f'{v}.fut'],env=env,stdout=log,stderr=subprocess.STDOUT,timeout=600,check=True)
  elapsed=time.perf_counter()-start
  description=subprocess.check_output(['file',str(binary)],text=True).strip()
  if arch:
   actual=subprocess.check_output(['lipo','-archs',str(binary)],text=True).strip()
   assert actual==arch,(str(binary),actual,arch)
  rows.append({'variant':v,'backend':backend,'seconds':elapsed,'target':arch or platform.machine(),'file':description,'futhark':compiler,'version':version,'CFLAGS':env['CFLAGS']})
  (r/'build-times.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows[-1],flush=True)
