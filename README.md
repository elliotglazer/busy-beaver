# Busy Beaver constructions and research evidence

This private repository archives the machines studied in this project, reproducible implementation evidence, and saved research notes. The entries distinguish physical implementation checks, mathematical calibration and internal consistency equivalences. They are pinned research records, not a claim that every entry is the current global champion.

| Construction | Working states | Evidence and present qualification |
|---|---:|---|
| [NF173](upstream/wlad-svennik/notes/nf-bb173/README.md) | 173 | Portable implementation certificates and written NF calibration. No new end-to-end Lean theorem claimed. |
| [NF+AxCount182](upstream/wlad-svennik/notes/nf-axcount-bb182/README.md) | 182 | Portable implementation certificates; full Rosser AxCount calibration includes written arguments. |
| [PA184](machines/pa184/README.md) | 184 | Exact table independently reconstructed; finite contracts and startup checked. Protocol A manuscript is conditional on inherited PA196 proof-translation and macro-contract inputs. |
| [ZF192](machines/zf192/README.md) | 192 | Pinned upstream table, program and paper; structural checks reproduced here. No new end-to-end verification claimed by this import. |
| [NF+CS197](upstream/wlad-svennik/notes/nf-cs-bb197/README.md) | 197 | Portable physical evidence; unrestricted Cantorian-to-strongly-Cantorian schema. Calibration uses a specified unpublished NF/NFU manuscript. |
| [C₀198, two variants](upstream/wlad-svennik/notes/c0-198/README.md) | 198 | Exact C₀ construction with consistency bounds; not identified with NF. |
| [Q218](machines/q218/README.md) | 218 | Historical paper result in PRA. Does not meet the current B = IΔ₀ + Ω₁ target; new B-specific objections must accompany old favorable receipts. |

## Verification standard

Paper results are being assembled to [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md). The [version 1.0 release record](releases/pa184-conditional-v1.0.md) specifies the conditional PA184 result and its tagged TeX/PDF package. No unconditional ordinary-consistency verification is claimed. An inherited unpublished assertion is either proved in the project or stated as a condition.

PRA is acceptable for PA and stronger-theory targets. Q retains its B target. This policy does not automatically lower an existing proof's metatheory. Ordinary syntactic consistency, native-calculus consistency and blank-tape nonhalting are distinct until their connecting arguments are established in the specified base.

Run `node machines/pa184/verify.cjs` for the independent PA184 finite reconstruction and `node evidence/check-tables.cjs` for imported table structures. The latter checks formatting, cardinalities, terminal labels, graph reachability and hashes only. Graph reachability is not blank-tape reachability.

[Import provenance](evidence/import-manifest.json) pins revisions and hashes. [PA184 construction notes](research-notes/pa184/construction/STATUS.md) preserve the original artifacts and explicitly correct their mathematical release scope. Q218 historical records are under `research-notes/q218/historical-review/`; their PRA acceptance must not be read as B acceptance.

Conversations, credentials and unrelated private material are excluded. Original notices remain with imported material. No blanket license for newly authored research is implied.

[Full saved research manifest](evidence/local-archive-manifest.json) | [Original supplied handoffs](handoffs/README.md) | [Q reproduction commands](research-notes/Q-REPRODUCTION.md).
