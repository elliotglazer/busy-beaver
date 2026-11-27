# A finite-boot-valid push-return protocol

The one-row edit is native `(17,1): (0,L,94) -> (1,R,18)`. Source ordinal
4328's CC3 is replaced by the existing closed19-instruction Push block.
The source has4359 instructions and197 distinct syntax DAG nodes. The
literal table has207 reachable working states. Its SHA256 is
`b790edc0534d1ce8c2eb651b84d9fe6eee1f6dd5beb4bd6a8f5a52d1a4eed428`.

All5668 symbolic source/branch cases pass, including8716 interior decoder
calls. The arithmetic runtime rows are unchanged. A literal blank run
reaches sourcepc25 after95210 steps, with head-2, gap60, physical register
file `[0,0,0,0,0,0,2,0,0] ++ [1]*38`, and no nonblank cells outside that
frame. Root independently constructed and matched all90 marked cells.
The extra spare fields are unused by source instructions; they are not
the proof stack. The first nine fields have counter2 and otherwise zero.

## Changed command contracts

After old AX or MP, Push saves T on the stack and clears T. The old Shift
then consumes exactly that newly saved value into H. Both old command
outputs have H=0 before this composition, so its observation cannot halt.
Explicit Shift is unchanged. Hence the complete new endpoints are:

- AX: `(0, oldAX.stack, 0, gate)`.
- Successful MP with v=d+x: `(0, pair(0,w), v, v)`.
- Failed MP: `(0,w,v,0)`, unchanged.

The gate and derived MP consequent remain available in the cache. This
repairs the semantic defect of the direct206 fallthrough experiment.

## Paper proof and fairness

For any AX followed by at least two Shifts, the new and old executions
have identical endpoints. Their first Shift can have different top
values, but the second overwrites top with head1. The intervening halt
tests are safe by the gate/head residue lemmas. Therefore the existing
POP, PUSH, DISCARD, head-selector and GEN macros retain their endpoints.
Failed MP calls inside those macros are unchanged.

The new gate selector is DISCARD; AX; Shift; POP^8. The extra Shift first
exposes the gate in T and consumes head1; the eight POP operations remove
heads2 through8 and the saved zero. MP compilation uses the existing
explicit-zero-padding construction, followed by newMP; Shift; POP. Shift
removes automatic zero and exposes the consequent; POP removes compiler
padding and resets D. Root independently reviewed the universal-store
compiler in review/push-return-compiler.md.

The new boot has the same scheduler boundary n=2, cursor0 and zeroStore.
The fetch/parse/counter subtree100 is unchanged. The pinned
SearchEnumeration.ax_word_candidate_bound and
SearchScheduler.uniform_ax_word_search establish fairness from counter2
for an AX-first uniformly halting word. SourceSchedulerCommands.boundary,
FetchCommandContract and candidate_contract_of_fetch connect that
scheduler to sourcepc25. The changed command blocks terminate on every
natural input and have the endpoints above, so the same scheduler proof
adapts. These are paper arguments relative to the reviewed pinned runtime
and unbounded frame contracts, not new kernel checks.

## Reduction evidence

Native17 is now a pure closed decoder pair, and q125/q129 admit additional
closed source reassociations. The first coordinated-walk receipt became
1500 NUL bytes; its hash and absent process handle are recorded in
push-return-walk-recovery-intake.json. That run has no credited result.
A separate bounded recovery receipt is used for the authorized rerun.

Fresh contexts include every actual decoder entrance through the new
95210-step boot and every interior entry from this protocol's complete
symbolic replay. There are10999 distinct contexts and642 boot entrances.
The targeted helper search on the newly pure return and its immediate
dispatch neighborhood exhausts five one-common-row pairs and4140 actions
without finding206. Any further candidate still requires complete source
and interior checks plus a new exact finite-boot witness.
