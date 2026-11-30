from pathlib import Path
import subprocess,time,json,statistics,random,re,struct,datetime,argparse
r=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--arm64-dir',type=Path,required=True)
parser.add_argument('--x86-dir',type=Path,required=True)
parser.add_argument('--metadata',type=Path,default=r/'metadata.json')
parser.add_argument('--output-dir',type=Path,default=r)
args=parser.parse_args()
roots={'arm64':args.arm64_dir.resolve(),'x86_64':args.x86_dir.resolve()}
meta=json.loads(args.metadata.read_text());variants=meta['variants'];results=[]
input_path=Path(meta['input'])
if not input_path.is_absolute():input_path=args.metadata.resolve().parent/input_path
r=args.output_dir.resolve();r.mkdir(parents=True,exist_ok=True)
def power():
 return subprocess.check_output(['pmset','-g','batt'],text=True).strip()
events=[]
def log_power():
 events.append({'time':datetime.datetime.now().isoformat(),'power':power()})
 (r/'power.json').write_text(json.dumps(events,indent=2))
 print(events[-1],flush=True)
log_power()
for arch,base in roots.items():
 for v in variants:
  for backend in ['c','multicore']:
   binary=base/f'{v}-{backend}'
   assert subprocess.check_output(['lipo','-archs',str(binary)],text=True).strip()==arch
   cases=[('[{"id":5,"score":2.5,"aux01":12,"aux04":-13}]',True,2.5),('[{"id":2,"score":2.5,"aux01":bad}]',v in ['succskip','skipothers'],0),('[{"id":2,"aux01":999999999999999999999999999999}]',v not in ['separate_int','shared_int'],0),('[{"id":2,"aux01":01}]',v not in ['separate_skip','shared_skip'],0)]
   for source,ok,value in cases:
    bs=source.encode();data=b'b\x02\x01  u8'+struct.pack('<q',len(bs))+bs
    p=subprocess.run([str(binary)],input=data,capture_output=True,check=True)
    out=p.stdout.decode().splitlines();assert out[0]==str(ok).lower() and float(out[1].removesuffix('f64'))==value,(arch,v,source,out)
print('All contract checks passed; all executable architectures verified.',flush=True)
for config in ['c','mc1','mc8']:
 timings={(a,v):[] for a in roots for v in variants}
 for repeat in range(4):
  rng=random.Random(182+repeat);order=variants.copy();rng.shuffle(order)
  for v in order:
   arches=list(roots);rng.shuffle(arches)
   for arch in arches:
    base=roots[arch];runtime=r/'runtime.txt';runtime.unlink(missing_ok=True)
    cmd=[str(base/f"{v}-{'c' if config=='c' else 'multicore'}"),'-t',str(runtime)]
    if config!='c':cmd+=['--num-threads',config[2:]]
    with open(input_path,'rb') as f:
     start=time.perf_counter();p=subprocess.run(['/usr/bin/time','-l',*cmd],stdin=f,capture_output=True,check=True);wall=time.perf_counter()-start
    out=p.stdout.decode().splitlines();assert out[0]=='true' and abs(float(out[1].removesuffix('f64'))-meta['expected'])<1e-4,(arch,v,out)
    sample={'wall':wall,'kernel':int(runtime.read_text().strip())/1e6,'rss':int(re.search(r'(\d+)\s+maximum resident set size',p.stderr.decode())[1])}
    assert sample['kernel']<wall+0.1,'Sleep interruption: reject batch.'
    if repeat:timings[arch,v].append(sample)
    print(config,arch,v,repeat,sample,flush=True)
  log_power()
 for (arch,v),samples in timings.items():
  row={'architecture':arch,'variant':v,'config':config,'samples':samples,'peak_rss':max(x['rss'] for x in samples)}
  for metric in ['wall','kernel']:
   row[metric+'_mean']=statistics.mean(x[metric] for x in samples);row[metric+'_sd']=statistics.stdev(x[metric] for x in samples)
  results.append(row)
 (r/'results-paired.json').write_text(json.dumps(results,indent=2)+'\n')
print('All paired measurements validated.',flush=True)
