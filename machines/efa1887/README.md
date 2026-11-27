# EFA1887

A deterministic binary blank-tape machine with 1,887 working states. Table SHA256: `7811e5ddd9ae66db50d2a7544bcfb77abab0a8d0462a93ae6abb3325622814d4`.

`TRANSFER.md` gives the exact EFA1 proof transfer for ordinary unrestricted consistency and conventional full literal histories. The ordinary 61-clause source is unchanged. The only semantic implementation change from independently reviewed EFA1922 is the explicit E/Q prefix-leaf exchange in `baseline-to-candidate.patch`; the new raw-state quotient preserves every reached physical transition. This is an author paper proof with independently implemented finite replay, pending independent review of the new transfer. It is not Lean-verified.

Run with Node, without external packages:

```
node verify-transfer.mjs
node rebuild.mjs
node semantic.mjs
node independent.mjs
node verify-corruptions.mjs
```

The literal replay includes 106,149,059 startup steps and all universal entry, return and core windows. `map.json` and `mask.bin` are the finite quotient certificate. `MANIFEST.json` binds this candidate. Files under `historical1921/` and `BASELINE-1921-TRANSFER.md` describe the previous 1921 snapshot; they do not define this candidate. The historical search is reference-only and keeps its old relative imports. Current exact reproduction is recorded in `reproduction.json`.

The reviewed1922 manuscript, complete PDF, ordinary source proof and prior review are under `reviewed1922/`. No Git or publication is performed by this packet.
