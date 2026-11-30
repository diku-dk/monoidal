from pathlib import Path
import subprocess,time,json,statistics,random,re,argparse,hashlib
p=argparse.ArgumentParser();p.add_argument('--binary',type=Path,required=True);p.add_argument('--inputs',type=Path,required=True);p.add_argument('--threads',type=int,choices=[2,4,8],default=8);p.add_argument('--output-dir',type=Path);args=p.parse_args()
r=args.output_dir or Path(__file__).resolve().parent;r.mkdir(parents=True,exist_ok=True);binary=args.binary.resolve();inputs=args.inputs.resolve()
assert subprocess.check_output(['lipo','-archs',str(binary)],text=True).strip()=='arm64'
metadata={x['fields']:x for x in json.loads((inputs/'metadata.json').read_text())}
env={'binary':str(binary),'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'architecture':'arm64','threads':args.threads,'warmups':1,'measured_repetitions':10,'power':[]}
def power():
 env['power'].append({'time':time.strftime('%Y-%m-%dT%H:%M:%S%z'),'state':subprocess.check_output(['pmset','-g','batt'],text=True).strip()})
 (r/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
power();timings={n:[] for n in range(2,7)}
for repeat in range(11):
 order=list(timings);random.Random(182+repeat).shuffle(order)
 for n in order:
  runtime=r/'runtime.txt';runtime.unlink(missing_ok=True)
  cmd=[str(binary),'--num-threads',str(args.threads),'-t',str(runtime)]
  with (inputs/f'fields{n}.in').open('rb') as f:
   start=time.perf_counter();q=subprocess.run(['/usr/bin/time','-l',*cmd],stdin=f,capture_output=True,check=True);wall=time.perf_counter()-start
  expected=float(re.search(r'expected_sum_id_5=([-\d.]+)',metadata[n]['generator_stats'])[1]);out=q.stdout.decode().splitlines()
  assert out[0]=='true' and abs(float(out[1].removesuffix('f64'))-expected)<1e-4,(n,out,expected)
  sample={'wall':wall,'kernel':int(runtime.read_text().strip())/1e6,'rss':int(re.search(r'(\d+)\s+maximum resident set size',q.stderr.decode())[1])}
  assert sample['kernel']<wall+0.1,'Sleep interruption; reject batch.'
  if repeat:timings[n].append(sample)
  print(n,repeat,sample,flush=True)
 power()
results=[]
for n,samples in timings.items():
 row={'threads':args.threads,'fields':n,'bytes':metadata[n]['bytes'],'records':int(re.search(r'records=(\d+)',metadata[n]['generator_stats'])[1]),'samples':samples,'peak_rss':max(s['rss'] for s in samples)}
 for metric in ['wall','kernel']:
  row[metric+'_mean']=statistics.mean(s[metric] for s in samples);row[metric+'_sd']=statistics.stdev(s[metric] for s in samples)
 row['MB_per_s']=row['bytes']/1e6/row['kernel_mean'];results.append(row)
(r/'results.json').write_text(json.dumps(results,indent=2)+'\n')
print('All 55 runs validated.',flush=True)
