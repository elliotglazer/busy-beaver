import {readFileSync,writeFileSync} from 'node:fs';
const here=new URL('.',import.meta.url),read=name=>readFileSync(new URL(name,here),'utf8');
let tex=read('../z9677.tex');
function edit(a,b){if(!tex.includes(a))throw Error('missing manuscript text '+a);tex=tex.replace(a,b);}
edit('A 9,677-state binary machine','A 2,364-state binary machine');
edit('Private research packet','Private research packet, version 2.0');
edit('to 9,677 working states.','to 2,364 working states using a tape-held instruction address and a checked quotient of the reachable transition cases.');
edit('receipt, the theorem is','reduced-table receipt, the theorem is');
edit('The 46 clauses are in','Appendix A prints the 46 clauses. Their machine-readable form is in');
edit('The finite quotient identifies controls','The initial finite quotient identifies controls');
edit('The exact startup has','The pre-quotient loader has');
edit('9678)\\rceil=14','2365)\\rceil=12');
const chars={'#':'\\#','_':'\\_','%':'\\%','&':'\\&','^':'\\textasciicircum{}','≤':'\\ensuremath{\\le}'};
function para(x){return Array.from(x,c=>chars[c]??c).join('').replace(/\b2\\textasciicircum\{\}k\b/g,'\\(2^k\\)').replace(/\b2\\textasciicircum\{\}25\b/g,'\\(2^{25}\\)');}
function md(name){
 const parts=read(name).trim().split(/\r?\n\r?\n/),out=[];
 for(const x of parts){
  if(x.startsWith('## Z data'))break;
  if(x.startsWith('## '))out.push('\\subsection{'+para(x.slice(3))+'}');
  else if(x.startsWith('# '))out.push('\\section{'+para(x.slice(2))+'}');
  else if(x.startsWith('1. '))out.push('\\begin{enumerate}\n'+x.split(/\r?\n(?=[234]\. )/).map(i=>'\\item '+para(i.slice(3))).join('\n')+'\n\\end{enumerate}');
  else out.push(para(x));
 }
 return out.join('\n\n');
}
const insert=md('HEADER-PROOF.md')+'\n\n'+md('PARTIAL-PROOF.md')+'\n\n';
edit('\\section{Primitive recursive witness maps',insert+'\\section{Primitive recursive witness maps');
tex=tex.slice(0,tex.indexOf('\\section{Finite data and checks}'))+"\\section{Finite data and checks}\nEach line of \\texttt{z2364.tm} gives the current state, read symbol, write symbol, direction and successor. State and symbol zero are initial. The 4,728 literal rows enumerate both read symbols in each of 2,364 working states; 2,364 is the separate halt. The SHA-256 digest of the LF-terminated bytes is\n\\begin{center}\\small\\ttfamily\n0c8fcb607b6bd079ebcc7c3633c26190\\\\\na2bbbe90f5a19f13f550a72c5ed87e38\n\\end{center}\nThe source calculus still comprises 46 rules. The 189-instruction interpreter retains the 7,088-bit rule image and the 14-stack initializer of the previous direct baseline. All labels are integer indices. The binary compiler uses unsigned action data \\(4q'+2[d=R]+w\\) within the signed 32-bit bound.\n\n\\begin{center}\n\\begin{tabular}{lr}\nDirect bit-stack expansion & 507,684\\\\\nStored image with instruction-specific stack routines & 9,677\\\\\nTape-held address with carried operation group & 3,096\\\\\nTape-held address with decoded operation group & 2,700\\\\\nFinal checked partial quotient & 2,364\n\\end{tabular}\n\\end{center}\nThe direct expansion took 44,065 representative stack cases and 1,420,288 exhaustive local binary cases. The 9,677-state baseline replayed 945 representative cases, 35,936 local binary cases and every full-table quotient row. An independent reader decoded every bit of every stored clause. Seven valid theorem fixtures discharged their intended goals, then rejected on a falsity target and on truncation. The source and semantic witnesses are unchanged in the reduced machine.\n\nBoth tape-header engines use a 106-state four-symbol core. The exhaustive windows in the main proof cover both coding layers. There are 704 literal core-graft equations outside three special boundary anchors. The complete decoded raw body has 1,498 binary states. The 1,305-state loader gives 2,803 raw working labels before the final partial quotient. Its cold run takes 1,077,965 transitions, leaves 1,029 exterior ones behind the guard and installs 7,103 logical cells with home at absolute column \\(-14,209\\).\n\nThe graph search takes a raw covered table and a finite observed-row mask. At each round it combines classes whose defined bit actions have the same output, direction and current target class wherever both are defined. It then recalculates target indices. Search order affects the proposed map. Correctness of the published object uses the direct 4,760 row comparisons against the independently parsed literal file; it does not require the search heuristic to be complete. The computer checks and input hashes are recorded in the companion packet. The construction and its calibration use no external semantic theorem.\n\\end{document}\n";
writeFileSync(new URL('z2364.tex',here),tex);

