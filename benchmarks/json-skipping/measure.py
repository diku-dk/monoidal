from pathlib import Path
import subprocess,time,json,statistics,random,re,struct
r=Path(__file__).resolve().parent
meta=json.loads((r/'metadata.json').read_text());variants=meta['variants'];results=[]
input_path=Path(meta['input'])
if not input_path.is_absolute():input_path=r/input_path
# Validate both shared-state semantics and the deliberate differences in acceptance.
for v in variants:
 cases=[('[{"id":5,"score":2.5,"aux01":12,"aux04":-13}]',True,2.5),
        ('[{"id":2,"score":2.5,"aux01":bad}]',v=='succskip',0),
        ('[{"id":2,"aux01":999999999999999999999999999999}]',v not in ['separate_int','shared_int'],0),
        ('[{"id":2,"aux01":01}]',v not in ['separate_skip','shared_skip'],0)]
 for backend in ['c','multicore']:
  for source,ok,value in cases:
   bs=source.encode();data=b'b\x02\x01  u8'+struct.pack('<q',len(bs))+bs
   p=subprocess.run([str(r/f'{v}-{backend}')],input=data,capture_output=True,check=True)
   out=p.stdout.decode().splitlines()
   assert out[0]==str(ok).lower() and float(out[1].removesuffix('f64'))==value,(v,source,out)
print('All 40 contract checks passed.',flush=True)
for config in ['c','mc1','mc8']:
 timings={v:[] for v in variants}
 for repeat in range(6):
  order=variants.copy();random.Random(182+repeat).shuffle(order)
  for v in order:
   runtime=r/'runtime.txt';runtime.unlink(missing_ok=True)
   binary=f'{v}-c' if config=='c' else f'{v}-multicore'
   cmd=[str(r/binary),'-t',str(runtime)]
   if config!='c':cmd+=['--num-threads',config[2:]]
   with open(input_path,'rb') as f:
    start=time.perf_counter();p=subprocess.run(['/usr/bin/time','-l',*cmd],stdin=f,capture_output=True,check=True);wall=time.perf_counter()-start
   out=p.stdout.decode().splitlines()
   assert out[0]=='true' and abs(float(out[1].removesuffix('f64'))-meta['expected'])<1e-4,(v,out)
   sample={'wall':wall,'kernel':int(runtime.read_text().strip())/1e6,'rss':int(re.search(r'(\d+)\s+maximum resident set size',p.stderr.decode())[1])}
   assert sample['kernel']<wall+0.1,'Possible sleep interruption; reject this batch.'
   if repeat:timings[v].append(sample)
   print(config,v,repeat,sample,flush=True)
 for v,samples in timings.items():
  row={'variant':v,'config':config,'samples':samples,'peak_rss':max(x['rss'] for x in samples)}
  for metric in ['wall','kernel']:
   row[metric+'_mean']=statistics.mean(x[metric] for x in samples);row[metric+'_sd']=statistics.stdev(x[metric] for x in samples)
  results.append(row)
 (r/'results.json').write_text(json.dumps(results,indent=2)+'\n')
print('All measured results validated.',flush=True)
