"""Bounded literal gap40 diagnostic; exact gap41 positive control."""
from pathlib import Path
import sys,json
P=Path(__file__).parent
sys.path.insert(0,str(P.parent/'pra-machine'))
from blank_initializer import read_table
import sweep_q283_frame_gap as audit

def filebits(values):
 out=[]
 for value in values:out += [0]+[1]*(value+1)
 return out

def main():
 table=read_table(P/'q283-merged-predecessor/machine.native.tm')
 sites=json.loads((P/'q-merged-native-vars.sites.json').read_text());cfg=audit.pa.s.graph_intervals(sites)
 site=1630;path,op,arg=sites[site];assert (op,arg)==('CI',1)
 dest=sites[cfg[site][1][0]][0];initial=[0]*9+[1]
 expected=initial.copy();expected[audit.rt.physical[arg]]+=1;expected.append(1)
 reports=[]
 for gap in (40,41):
  tape={-1,gap}|{j for j,bit in enumerate(path) if bit=='1'}|{gap+1+j for j,bit in enumerate(filebits(initial)) if bit}
  targets=[]
  for extra in range(5):
   G=gap+extra
   targets.append({-1,G}|{j for j,bit in enumerate(dest) if bit=='1'}|{G+1+j for j,bit in enumerate(filebits(expected)) if bit})
  state=84;head=0;status='NO_CORRECT_RETURN_WITHIN_BOUND';witness=None;seen={}
  for steps in range(2000):
   if steps and state==84 and {x-head for x in tape} in targets:
    status='CORRECT';break
   configuration=(state,head,tuple(sorted(tape)))
   if configuration in seen:
    status='PROVED_REPEATING_CONFIGURATION'
    witness={'first_step':seen[configuration],'second_step':steps,'state':state,'head':head}
    break
   seen[configuration]=steps
   bit=int(head in tape);row=table[state,bit]
   if bit==0 and row[2]==state:
    if row[1]==1 and (not tape or head>max(tape)) or row[1]==-1 and (not tape or head<min(tape)):
     status='PROVED_INFINITE_BLANK_DRIFT'
     witness={'state':state,'head':head,'row':row,'remaining_one_cells':sorted(tape)}
     break
   w,d,state=row
   if w:tape.add(head)
   else:tape.discard(head)
   head+=d
  reports.append({'gap':gap,'status':status,'steps':steps,'source_site':site,'path':path,
                  'initial_physical_file':initial,'witness':witness})
 assert reports[0]['status']!='CORRECT'
 assert reports[1]['status']=='CORRECT'
 (P/'q283-gap40-concrete-check.json').write_text(json.dumps({
  'scope':'Bounded literal table diagnostic at gap40, with an exact gap41 positive control. A repeating configuration or blank-frontier drift would be a proof of failure; a bounded nonreturn by itself is not.',
  'results':reports},indent=2)+'\n')
 print(json.dumps([{k:v for k,v in r.items() if k!='witness'} for r in reports]))

if __name__=='__main__':main()
