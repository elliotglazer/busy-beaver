"""Package exact current artifacts and explicitly separate their proof scopes."""
from pathlib import Path
import json,hashlib,datetime
P=Path(__file__).resolve().parent
def load(n):return json.loads((P/n).read_text())
def sha(n):return hashlib.sha256((P/n).read_bytes()).hexdigest()
def main():
    startup=load('no-push-original-startup.json')
    assert startup['exact_full_configuration_equal']
    assert not startup['edited_row_visits_before_canonical_frame']
    original=load('no-success-push-original-receipt.json')
    assert original['symbolic_primitive_check']['status']=='PASS'
    original_sha=sha(original['literal_file'])
    assert original_sha==original['literal_sha256']
    for name in ('no-push-original-fold-receipt.json','no-push-pop-fold-receipt.json','pop-decoder-fold-receipt.json'):
        assert load(name)['success']==[]
    out={
      'packaged_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'status':'CONVENTIONAL_REVIEW_ONLY_CONDITIONAL_ON_PINNED_PA196_PROOFS',
      'state_target':191,'best_literal_states_this_round':196,'target_met':False,
      'original_return_without_success_zero_push':{
        'literal_file':original['literal_file'],'sha256':original_sha,
        'states':196,'transitions':392,'source_instructions':3793,
        'surviving_control_edges_checked':4933,'full_symbolic_primitive_cases':4934,
        'startup':startup,'paper_proof':'NO-SUCCESS-PUSH.md',
        'independent_root_startup':'../review/mp-no-zero-push-independent-startup.json',
        'independent_root_command_proof':'../review/mp-no-zero-push-compiler.txt',
        'scope':'Conventional proof of the changed source and proof words, exact symbolic physical checks and exact startup equality, conditional on the pinned original arithmetic-runtime, scheduler and numerical-calculus proofs. No kernel validation.'},
      'automatic_pop_return':{
        'literal_file':'return-pop-302.native.tm','sha256':sha('return-pop-302.native.tm'),
        'states':196,'full_symbolic_primitive_cases':4959,'blank_halt_step':42845,
        'status':'REJECTED_AS_BLANK_START_CONSISTENCY_MACHINE',
        'normal_frame_paper_proof':'RETURN-POP-COMPILER.md',
        'arithmetic_spot_checks':load('pop-command-word-checks.json')['cases']},
      'combined_automatic_pop_and_zero_push_deletion':{
        'literal_file':'no-success-push-pop-196.native.tm',
        'sha256':sha('no-success-push-pop-196.native.tm'),
        'states':196,'full_symbolic_primitive_cases':4934,'blank_halt_step':42845,
        'status':'REJECTED_AS_BLANK_START_CONSISTENCY_MACHINE'},
      'bounded_fold_receipts':['pop-decoder-fold-receipt.json','no-push-original-fold-receipt.json','no-push-pop-fold-receipt.json'],
      'no_lean_build':True,'no_remote_execution':True,
      'report_hashes':{n:sha(n)for n in ('NO-SUCCESS-PUSH.md','RETURN-POP-COMPILER.md')}
    }
    (P/'return-pop-round-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'status':out['status'],'best_states':196,'target_met':False}))
if __name__=='__main__':main()
