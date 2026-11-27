from pathlib import Path
p=Path(__file__).resolve().parent/'check_efa_candidate.py';s=p.read_text();(p.parent/'check_efa_candidate_v1.py').write_text(s)
s=s.replace('def frame(pad):',"def frame(pad,entry='1'):").replace('right=[1]+[0]*(pad-1)+[1]',"assert all(x in '01' for x in entry) and len(entry)<=pad\n right=[int(x)for x in entry]+[0]*(pad-len(entry))+[1]")
s=s.replace('def start_trace(T,start,pad,limit=100000,coverage=None):',"def start_trace(T,start,pad,limit=100000,coverage=None,entry='1'):").replace('enumerate(frame(pad))','enumerate(frame(pad,entry))')
s=s.replace("a.add_argument('--skip-startup',action='store_true')","a.add_argument('--entry-path',default='1');a.add_argument('--skip-startup',action='store_true')")
s=s.replace("'frame_padding':args.pad","'frame_padding':args.pad,'entry_path':args.entry_path")
s=s.replace('start_trace(T,start,args.pad,coverage=coverage)','start_trace(T,start,args.pad,coverage=coverage,entry=args.entry_path)')
p.write_text(s)
print('Added explicit source-entry path; preserved prior exact checker as v1.')
