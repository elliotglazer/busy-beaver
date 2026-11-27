import urllib.request,json,concurrent.futures
from pathlib import Path
subs={'candidate-k215':'37900921e30de0ed9bec11ad7445486dd624e9bb','candidate-k216':'fe2b9e92d30cb2347c96fcec0a61289e57b3b4be','candidate-k218':'fc2a2135f391a9a90e7d6a2d4ceca0588c7900e3','candidate-k219':'f8b775d6cdc8229e558610c9d8a2d3c8284cfd44','references':'2a8c631623b159c852af2270cb4b53c9c41db546','k219-engine-rebase':'2d8a47d6d73c0decbce71db686d1ba7e0975a44f','k218-context-allocation':'caa31580dc1348e069936a6df40afa1fa9977015'}
def f(item):
 name,sha=item
 try:
  d=json.load(urllib.request.urlopen(f'https://api.github.com/repos/VladimirReshetnikov/ProveIt/git/trees/{sha}?recursive=1'))
  matches=[x for x in d['tree'] if any(w in x['path'].lower() for w in ['engine','frozen','archive','manifest','index'])]
  Path(__file__).with_name(name+'-tree.json').write_text(json.dumps(d))
  return name,d.get('truncated'),len(d['tree']),[(x['path'],x.get('size'),x['type']) for x in matches]
 except Exception as e:return name,str(e)
for row in concurrent.futures.ThreadPoolExecutor(max_workers=4).map(f,subs.items()):print(json.dumps(row),flush=True)
