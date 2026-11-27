from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
def rd(n):
    return json.loads((HERE/n).read_text())
def main():
    names=['STUDY.md','REPORT.md','TRANSLATIONS.md','HORN.md','checker_repair.py','descent_check.py',
           'descent_price.py','descent-price.json','layout_descent.py','descent-layout.json',
           'descent-layout.sites.json','cost_descent_backend.py','descent-backend.json',
           'horn_source.py','horn-source.json','horn-program.sites.json','binary_register_backend.py',
           'horn-binary.json','horn-reference.tm.gz','audit_reference.py','horn-reference-audit.json',
           'incoming_partition.py','incoming-partition.json','merged_descent.py','merged-descent.json',
           'merged-direct.sites.json','merged-horn.sites.json','test_bracket_commutation.py',
           'CARTESIAN.md','cartesian_pa.py','cartesian.json','cartesian.sites.json',
           'tagged_cartesian.py','tagged-cartesian.json','tagged-cartesian.sites.json',
           'cartesian_axes.py','cartesian-axes.json','cartesian-axes.sites.json',
           'split_gate.py','split_replay.py','split-gate.json','split-one-gate.json',
           'split-replay.json','split-one-replay.json','split-alloc-32/candidate.native.tm',
           'split-one-alloc-32/candidate.native.tm','coupled_incoming.py','coupled-incoming.json',
           'ITERATION.md','cartesian_iter.py','cartesian-iterator.json','cartesian-iterator.sites.json',
           'cartesian-iterator21.json','cartesian-iterator21.sites.json','test_iteration.py',
           'cartesian_all.py','cartesian-all.json','cartesian-all.sites.json']
    hashes={n:hashlib.sha256((HERE/n).read_bytes()).hexdigest() for n in names}
    inc=rd('incoming-partition.json')
    obj={'status':'TARGET_OPEN','state_target':191,'qualified_best':196,
         'reference_binary':rd('horn-binary.json'),'fixtures':rd('horn-reference-audit.json'),
         'independent_replacement_search':{k:v for k,v in inc.items() if k!='per_state'},
         'kernel_replay':False,'new_qualified_record':False,'hashes':hashes,
         'commands':['python -B '+n for n in ('checker_repair.py','descent_price.py','descent_check.py',
                    'test_bracket_commutation.py','layout_descent.py','cost_descent_backend.py',
                    'horn_source.py','binary_register_backend.py','audit_reference.py','incoming_partition.py',
                    'merged_descent.py','package_receipt.py')]}
    (HERE/'receipt.json').write_text(json.dumps(obj,indent=2)+'\n')
if __name__=='__main__':
    main()
