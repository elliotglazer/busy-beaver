from pathlib import Path
p=Path(__file__).resolve().parent/'check_efa_candidate.py';s=p.read_text();(p.parent/'check_efa_candidate_v2.py').write_text(s)
s=s.replace("def frame(pad,entry='1'):","def frame(pad,entry='1',spares=1):").replace('physical_file=[0,0,0,0,0,0,2,0,0,1]','physical_file=[0,0,0,0,0,0,2,0,0]+[1]*spares')
s=s.replace("coverage=None,entry='1'):","coverage=None,entry='1',spares=1):").replace('frame(pad,entry)','frame(pad,entry,spares)')
s=s.replace("a.add_argument('--entry-path',default='1')","a.add_argument('--spares',type=int,default=1);a.add_argument('--entry-path',default='1')")
s=s.replace("'entry_path':args.entry_path","'entry_path':args.entry_path,'spare_registers':args.spares")
s=s.replace('entry=args.entry_path)','entry=args.entry_path,spares=args.spares)')
p.write_text(s)
