# KP987: ordinary consistency and a numerical Busy Beaver bound

**Version 1.0, November 29, 2026.** EFA + Con(KP) proves that for every numeral b, KP has no ordinary proof of BB(987) = b. The table counts working states and uses a separate halt. KP includes ordinary successor-closed Infinity and full set induction. [Manuscript (PDF)](kp987.pdf) · [TeX](kp987.tex) · [Literal machine](sat/kp987.tm) · [Independent paper audit](KP-AUDIT.md)

## Release inventory

| ID | Claim or finding | Evidence and application |
|---|---|---|
| K1 | The 33 rules have ordinary KP consistency strength. | The [calculus proof](schema/PROOF.md) derives ordinary Infinity from serial membership by collecting bounded rank certificates and taking least local ranks. It also derives ordinary universal instantiation and induction. [Literal rules](schema/rules.json) |
| K2 | Every field the machine accepts decodes soundly, including malformed fields. | Names inject whole binary trees into variable indices. Sort-specific constructor headers commute with substitution of raw fields. Disequality, nonfreeness and boundedness are checked at each rule. [33-rule encoding](encoding/serial33/TRANSFER.md) · [Independent audit](KP-AUDIT.md) |
| K3 | Shortlex search and stack execution implement finite native proof search. | The inherited [fused compiler invariant](../kp-fused-20261128/TRANSFER.md) covers the stack scans and reachable controls. The compiler-free [source checker](schema/verify.mjs) checks the 33 rules, 66 accepted and 66 corrupted heads, and two physical mutations. The [forest checker](encoding/serial33/verify.mjs) binds 1,154 operations and the startup to the new representation. |
| K4 | KP987 implements that search on the blank tape. | The [quotient proof](sat/KP987.md) and [receipt](sat/kp987-verified.json) check the start, 2,170 transition equations and the halt, and replay 9,966,192 moves. The map gives the same tape, head and related control after every covered step. The proof of coverage for the entire run is inherited under K3. |
| K5 | The outer metatheory is EFA with ordinary Con(KP). | The supplied history bounds the extraction and ordinary proof printer. KP supplies the reverse translation, including the harder serial-to-ordinary Infinity proof. The [numerical deduction](../sefa-bb-determination-20261127/NUMERICAL-DETERMINATION.md) gives an elementary transformation of proofs of numerical bounds into contradiction proofs. See §4 of the manuscript. |
| K6 | Objections and review scope | The [independent review](KP-AUDIT.md) examined use of Collection before ordinary Infinity, coherence of overlapping rank certificates, equality substitution under binders, malformed names and formula roots, ordinary proof cuts, and the external versus internal proof requirements. The reviewed machine and rules are identified by SHA-256. |

The scoped agent audit and maintainer replays are **paper-level verification**. The finite checks bind the implementation and evidence. The donor compiler's unbounded execution proof is a mathematical input as described in K3. This release follows [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). See the [project scope](PROJECT.md) and [checksums](SHA256SUMS).

## Reproduction

From this directory, with Node.js v24.22.3:

```sh
node schema/verify.mjs
node encoding/serial33/verify.mjs
node sat/cross-replay.mjs encoding/serial33 kp987
pdflatex -interaction=nonstopmode -halt-on-error kp987.tex
```

The three tables in these checks have 1,125, 1,038 and 987 working states respectively. The final table's SHA-256 is `8838378b0ea015e9351efa4464cd31a8a3497bfba60cd1e54325ee30f08b51a8`. The [previous 1,413-state bound](../efa-row-bounds-20261129/KP1413.md) remains independently reproducible. The intermediate [1,345-state argument](../efa-row-bounds-20261129/KP1345.md) retains all 48 earlier rules.

