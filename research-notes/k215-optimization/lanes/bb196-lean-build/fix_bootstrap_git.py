from pathlib import Path
H=Path(__file__).resolve().parent
p=H/'remote_bootstrap.py';s=p.read_text();s=s.replace("env=dict(os.environ)","env=dict(os.environ);env.update({'GIT_CONFIG_COUNT':'1','GIT_CONFIG_KEY_0':'http.sslBackend','GIT_CONFIG_VALUE_0':'openssl'})")
old="  run([GIT,'init',WS],'git_init',timeout=120);run([GIT,'-C',WS,'remote','add','origin','https://github.com/jamesyc/BusyBeaver.git'],'git_remote',timeout=120);run([GIT,'-C',WS,'fetch','--depth=1','origin',PIN],'git_fetch',timeout=300);run([GIT,'-C',WS,'checkout','--detach','FETCH_HEAD'],'git_checkout',timeout=120)"
new="  run([GIT,'init',WS],'git_init',timeout=120);run([GIT,'-C',WS,'remote','add','origin','https://github.com/jamesyc/BusyBeaver.git'],'git_remote',timeout=120)\n head=subprocess.run([str(GIT),'-C',str(WS),'rev-parse','HEAD'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True).stdout.strip()\n if head!=PIN:\n  run([GIT,'-C',WS,'fetch','--depth=1','origin',PIN],'git_fetch',timeout=300);run([GIT,'-C',WS,'checkout','--detach','FETCH_HEAD'],'git_checkout',timeout=120)"
assert old in s;s=s.replace(old,new);p.write_text(s)
p=H/'prepare_bootstrap_v2.py';s=p.read_text().replace('ssm-bootstrap-v2.json','ssm-bootstrap-v3.json');(H/'prepare_bootstrap_v3.py').write_text(s)
p=H/'package_probes.py';s=p.read_text().replace('ssm-probes-v1.json','ssm-probes-v2.json');(H/'package_probes_v2.py').write_text(s)
