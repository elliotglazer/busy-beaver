import {readFileSync,writeFileSync} from 'node:fs';
const folder=new URL('.',import.meta.url),read=n=>readFileSync(new URL(n,folder),'utf8');
let text=read('frozen/z9677.tex');
function one(a,b){if(!text.includes(a))throw Error('missing manuscript anchor '+a);text=text.replace(a,b);}
one('A 9,677-state binary machine','A 1,739-state binary machine');
one('Private research packet','Private research packet, version 4.0');
one('to 9,677 working states.','to 1,739 working states. The machine stores a rule\\textquotesingle s substitution fields in one stack, restores that stack after every occurrence, and checks its folded transition table on all reachable read cases.');
const start=text.indexOf('\\section{Certificate reader and search}'),end=text.indexOf('\\section{Primitive recursive witness maps');
if(start<0||end<=start)throw Error('missing physical range');
text=text.slice(0,start)+read('pooled-search.tex')+'\n\n'+text.slice(end);
one('9678)\\rceil=14','1740)\\rceil=11');
one('The selected uncompressed rule image is a constant.','The selected prefix-coded rule image is constant. All fields parsed in one command consume at most the candidate length in bits. Each splice scans and restores no more than that whole pool; at most six bounded field skips and one selected-field parse occur per splice. The number of splices in a command is bounded by the fixed rule image. The same polynomial trial bounds up to constant factors therefore apply to the pooled computation.');
one('The 46 clauses are in \\texttt{rules.json}.','Appendix A prints all 46 clauses. Their machine-readable copies are in the companion rules file.');
const app=text.indexOf('\\section{Finite data and checks}');if(app<0)throw Error('missing finite data');
text=text.slice(0,app)+read('finite-data.tex');
writeFileSync(new URL('z1739.tex',folder),text);

