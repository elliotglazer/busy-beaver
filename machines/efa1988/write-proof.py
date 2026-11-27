from pathlib import Path
p=Path(__file__).parent
s=(p/'research/efa2049.tex').read_text()
changes={'2,049':'1,988','efa2049.tm':'efa1988.tm','0,\\ldots,2048':'0,\\ldots,1987','terminal control is 2049':'terminal control is 1988','4,098 rows':'3,976 rows','2640d92a46814015fd6109f457e8279011cea9ace3c7819ccda1cde7964f9692':'8f899eca81c37f4aa19b1ce0005173cc4b54f8686ed4bb47ce747c204d2526df','less than 2049':'less than 1988','2049. Tape':'1988. Tape','raw halt to 2049':'raw halt to 1988','2,469':'2,447','4,168':'4,054','4,938':'4,894','2,282 startup':'2,168 startup','1004489':'94303117','f6e0bad1a4e6b8d5dc3308a525e887496a52dd0fdfbaa933e7de668f2f507092':'8b0696f14309d10364844d554f91072276ffbabc6ebc7ebebeb69644b5f37e084f'}
# Replace the mask separately: keep its exact 64 hexadecimal bytes.
changes['f6e0bad1a4e6b8d5dc3308a525e887496a52dd0fdfbaa933e7de668f2f507092']='8b0696f14309d10364844d554f91072276ffbabc6ebc7ebeb69644b5f37e084f'
for a,b in changes.items():
 assert a in s,a
 s=s.replace(a,b)
a=s.index('\\paragraph{Cold startup.}')
b=s.index('\\paragraph{Addresses and stack operations.}')
s=s[:a]+r'''\paragraph{Cold startup.}
The initializer prints the 6,835 ROM bits densely, then expands each
bit $b$ into the represented pair $1b$. The greatest zero run in this
fixed payload is nine. It prints ten zeros, a leading sentinel one,
the payload, a trailing sentinel one, and twelve zeros, with one
alignment zero. This is a fixed 6,860-bit word. The existing block
printer uses width eight, 858 blocks, and four padding zeros.

After finding the right ten-zero marker the converter erases the
trailing sentinel and works right to left. At a frontier $j$, the
unprocessed prefix ends at $j$, the next two cells are zero, and the
already expanded suffix starts at $j+3$. It erases the next source
bit $b$, writes a high one at $j+2$, and shifts the expanded suffix
right by one cell while carrying $b$. Each old high bit is one;
the first zero high bit ends the carry. The reverse scan walks the
new high bits back to the erased zero, establishing the same
frontier invariant one position left. A zero source bit probes
left to a one or the ten-zero marker, then restores the frontier.
The leading sentinel prevents source zeros from blending with the
marker. Processing that sentinel creates a leading $11$ pair;
detecting the left marker changes it to the last leading $01$
delimiter. Fixed walks install the other delimiters and the two
zero guard bits. The final scan appends the trailing delimiters and
returns to the guard.

For this theorem the initializer obligation is only its single,
fixed blank run. Two implementations replay that entire run, using
a byte array and a set of signed coordinates. After
$B=94,303,117$ transitions the head is at $-6869$, at the first
delimiter of precisely the required 6,847-symbol logical file.
Both guard bits and the right exterior are zero, and 860 harmless
ones remain left of the guard. No earlier transition halts or
enters the file engine. The second replay checks the projected
literal table on every one of those transitions. Thus bounded
finite induction verifies this constant postcondition in EFA;
no uniform decompression claim is needed. Two further boot moves
enter the canonical first instruction. The raw initializer has
1,128 printer states and 150 converter states. Its larger runtime
changes only the fixed startup constant in the bounds below.

'''+s[b:]
s=s.replace('There are $4t+14$ bits per row.','There are $4t+14$ bits per row. Twelve control bits are retained as a fixed convention, although eleven would suffice for this table.')
s=s.replace('node build.mjs\nnode verify-semantics.mjs\nnode verify-physical.mjs','node experiment.mjs\nnode verify-semantics.mjs\nnode independent.mjs\nnode verify-corruptions.mjs')
s=s.replace('and width 14; it does not','and dense-printer width eight; it does not')
s=s.replace('The independent physical review enumerates windows without calling','The independent physical replay enumerates windows without calling')
s=s.replace('The conclusion is an independently reviewed paper proof with finite\nreplay evidence.','The semantic changes from EFA2120 to this unchanged 144-instruction\nVM received an independent paper review at the EFA2049 stage. The\nnew initializer is separately bound by the complete fixed-run replay.\nThe conclusion is a paper proof with finite replay evidence.')
assert '2049' not in s or s.count('2049')==1
(p/'efa1988.tex').write_text(s,encoding='utf8',newline='\n')