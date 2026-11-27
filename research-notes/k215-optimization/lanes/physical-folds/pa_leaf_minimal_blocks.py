from pa_leaf_entry_blocks import *
blocks=[]
for r in out:
 for guard in r['sufficient_suffixes']:
  bit=r['read'];q=r['state']; tape={i-len(guard):int(c)for i,c in enumerate(guard)};tape[0]=bit
  expected=dict(tape);w,d,z=r['canonical_action'];expected[0]=w;trace=[];h=0
  for step in range(1,21):
   assert h in tape,(r,guard,trace)
   b0=tape[h];w0,d0,z0=e.T[q,b0];trace.append([q,b0,w0,d0,z0]);tape[h]=w0;h+=d0;q=z0
   if(q,h,tape)==(z,d,expected):break
  else:raise AssertionError((r,guard))
  blocks.append({k:r[k] for k in ('state','read','opcode','canonical_action')}|{'sufficient_suffix':guard,'old_steps':step,'new_steps':1,'old_row_sequence':trace,'scope':'Exact identity on the displayed suffix/current-bit word with arbitrary exterior.'})
(HERE/'pa196-leaf-entry-minimal-blocks.json').write_text(json.dumps(blocks,indent=2)+'\n')
print('MINIMAL BLOCKS',len(blocks))
