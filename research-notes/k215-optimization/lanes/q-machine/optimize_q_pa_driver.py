"""One bounded reassociation of Q's PA-driver AX interval."""
import json
import time
import q_pa_driver as q
import word_dp

word_dp.e.mac = q.mac
started = time.monotonic()
source = word_dp.optimize(q.source, 503, 503+q.sp.size(q.emitter),
                          q.tokens, width=1, zero_bound=6)
assert q.s.graph_intervals(q.s.sites(source)) == q.s.graph_intervals(q.s.sites(q.source))
report = q.emit_report(source, 'q-pa-driver-optimized.sites.json',
                      {'before': q.s.metrics(q.source),
                       'seconds': time.monotonic()-started,
                       'whole_source_CFG_unchanged': True})
print(json.dumps(report))
