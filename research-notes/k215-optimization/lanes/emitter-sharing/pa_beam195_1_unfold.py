from pathlib import Path
HERE=Path(__file__).resolve().parent
body=(HERE/'pa_beam195_unfold.py').read_text(encoding='utf-8-sig').replace('beam-promising-0.json','beam-promising-1.json').replace('allocated-beam195-0','allocated-beam195-1').replace('beam195-0-unfolded','beam195-1-unfolded')
exec(compile(body,'beam195_1_unfold','exec'))
