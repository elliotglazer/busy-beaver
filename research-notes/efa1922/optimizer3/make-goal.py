from pathlib import Path
p=Path(__file__).parent
s=(p.parent/'efa1988-20261127/bytecode.mjs').read_text()
s=s.replace('let variables=0;','let variables=0;\n if(codeOptions.goalRecord)records.push([...tokens(spec.goal)].reverse().map(String).concat(["G","E"]));',1)
s=s.replace('return {tokens,records:coded,variables,tree:nodes[0],codes:Object.fromEntries(codes),expanded};','return {tokens,records:codeOptions.goalRecord?coded.slice(1):coded,bootstrap:codeOptions.goalRecord?coded[0]:"",variables,tree:nodes[0],codes:Object.fromEntries(codes),expanded:codeOptions.goalRecord?expanded.slice(1):expanded};')
s=s.replace('const {tokens,records,variables,tree,codes}=bytecode(spec,m,opts);','const {tokens,records,bootstrap,variables,tree,codes}=bytecode(spec,m,opts);')
s=s.replace('const next=clear(cursor,copy(rom,cursor,select));','const next=clear(cursor,copy(rom,cursor,opts.goalRecord?skip:select));')
a='let start=dispatch;for(const b of tokens(spec.goal))start=push(goal,b,start);bind(setup,copy(C,input,start));'
b='let start;\n if(opts.goalRecord)start=clear(cursor,copy(rom,cursor,run));\n else {start=dispatch;for(const b of tokens(spec.goal))start=push(goal,b,start);}\n bind(setup,copy(C,input,start));'
assert a in s;s=s.replace(a,b)
s=s.replace("const romBits=records.join('').split('').map(Number)","const romBits=(bootstrap+records.join('')).split('').map(Number)")
s=s.replace('romBits,records,initial,image:romBits','romBits,records,bootstrap,initial,image:romBits')
(p/'goal-bytecode.mjs').write_text(s,encoding='utf8',newline='\n')
s=(p/'search.mjs').read_text().replace("from '../efa1988-20261127/bytecode.mjs'","from './goal-bytecode.mjs'")
s=s.replace('[0,1,2,3,4,5,6,8,10,12,16]','[2,4,6,8]').replace('deferCursor:true','deferCursor:true,goalRecord:true')
s=s.replace("'map.json'","'goal-map.json'").replace("'mask.bin'","'goal-mask.bin'").replace("'prices.json'","'goal-prices.json'").replace("+'.tm'","+'-goal.tm'")
(p/'goal-search.mjs').write_text(s,encoding='utf8',newline='\n')