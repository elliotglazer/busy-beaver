from pathlib import Path
root=Path(__file__).resolve().parent
cap=(root/'capture_engine.py').read_text(encoding='utf-8-sig').replace('exec(top,ns)','exec(top.replace("ax-implicit-mp","cold-selector206"),ns)').replace('warm-engine-windows.json','selector-engine-windows.json')
exec(compile(cap,'capture-selector','exec'),{'__file__':str(root/'capture_engine.py')})
scan=(root/'full_engine_rejoin.py').read_text(encoding='utf-8-sig')
scan=scan.replace("exec(initial.split(", "initial=initial.replace('ax-implicit-mp','cold-selector206')\nexec(initial.split(")
scan=scan.replace("range(44442)","range(54)").replace("assert tick==44441","assert tick==53").replace('warm-engine-windows.json','selector-engine-windows.json').replace('full-engine-rejoin.json','selector-engine-rejoin.json')
exec(compile(scan,'scan-selector','exec'),{'__file__':str(root/'full_engine_rejoin.py')})

