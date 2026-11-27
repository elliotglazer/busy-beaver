"""Extract ordinary NF192 register sites and independently rerender its physical instructions."""
import hashlib
import json
import re
from pathlib import Path

out = Path(__file__).resolve().parent
release = out.parent / "NF_AxCount_194"
src = release / "lean" / "upstream"
def sha(data):
    return hashlib.sha256(data).hexdigest()

source = (src / "MachineSourceData.lean").read_text(encoding="utf8")
packed = source.split("def packedSites", 1)[1].split("abbrev siteCount", 1)[0]
blocks = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", packed)]
sites = []
for pc in range(3089):
    payload = (blocks[pc//32] >> (40*(pc%32))) % (1<<40)
    address = bin(payload >> 6)[3:]
    sites.append([address, ("CI","CD","CB","CC")[payload%4], (payload>>2)%16])
raw = json.dumps(sites,separators=(",",":")).encode("ascii")
(out/"nf192.sites.json").write_bytes(raw+b"\n")
table = (src/"MachineTable.lean").read_text(encoding="utf8")
names = re.findall(r'"([^"]+)"',table.split("def stateNames",1)[1].split("theorem stateNames_size",1)[0])
pairs = table.split("def instructionPair",1)[1].split("def machine",1)[0]
ops = re.findall(r"⟨(true|false), \.(left|right), (?:some \((\d+) : State\)|(none))⟩",pairs)
assert len(names)==192 and len(ops)==384
rows = ["#! start "+names[185]]
for i,(wr,dr,t,h) in enumerate(ops):
    rows.append(f"{names[i//2]} {i%2} {int(wr=='true')} {'L' if dr=='left' else 'R'} {names[int(t)] if t else 'halt'}")
physical = ("\n".join(rows)+"\n").encode("ascii")
assert physical == (release/"reference"/"NF192.tm").read_bytes()
(out/"nf192.rerendered.tm").write_bytes(physical)
odd = [(i,r) for i,r in enumerate(sites) if r[1]=="CD" and r[0].endswith("1")]
print(len(sites),sites[0],odd,sha(raw),sha(raw+b"\n"),sha(physical))
