import {rules,makeVM} from './schema.mjs';
import {headerMachine} from '../efa-fused-20261127/backend/research/fused.mjs';
import {denseLoader} from '../z1618-20261127/loader.mjs';
for(const mode of ['original','exact','sandwich','continuation','split','power','power-exact','power-cont','unique'])for(const guard of mode==='original'?['side']:['side','bind']){
 const r=rules(mode,guard),v=makeVM(0,4,mode,guard),h=headerMachine(v,'group','decode');
 console.log(JSON.stringify({mode,guard,clauses:r.rules.length,rom:v.romBits.length,vm:v.program.length,raw:denseLoader(h.table,v.initial,8).table.length/2}));
}
