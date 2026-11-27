"""Read-only exact source checks. Does not certify the mathematical proof."""
from pathlib import Path
import hashlib,json,time
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'AGENTS.md').is_file() and (p/'lanes').is_dir())
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 start=time.process_time();data=(HERE/'source-pins-v1.json').read_bytes()
 assert sha(data)=='0e5ffd509d7596c869d0f7e39a3b8a52f570f4648307e31d02acc19e66b56d8a','pin manifest changed'
 pins=json.loads(data)['inputs']
 for key,item in pins.items():
  b=(ROOT/item['path']).read_bytes()
  assert len(b)==item['bytes'] and sha(b)==item['sha256'],key
 assert time.process_time()-start<25
 print(json.dumps({'pass':True,'source_pins':len(pins),'process_seconds':time.process_time()-start,'writes':0,'proof_runs':0,'builds':0,'remote_actions':0}))
if __name__=='__main__':main()
