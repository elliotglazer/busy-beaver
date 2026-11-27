# PA184 conditional release and research archive

Version 1.0, 27 November 2026. Tag: `pa184-conditional-v1.0`.

This release records **Protocol_A tracked author verification** for the conditional PA184 theorem in the [complete manuscript](../research-notes/pa184/construction/protocol-a/pa184.tex), with its [PDF](../research-notes/pa184/construction/protocol-a/pa184.pdf), [project brief](../research-notes/pa184/construction/protocol-a/PROJECT.md), [application inventory](../research-notes/pa184/construction/protocol-a/INVENTORY.md) and [findings](../research-notes/pa184/construction/protocol-a/FINDINGS.md). It does not certify the unconditional ordinary-consistency target.

## Exact scope

The physical result is PA's equivalence between halting of the exact 184-state literal and the pinned register program. The native proof calculus and abstract word search are linked by explicit proof-code constructions. The equivalence with ordinary Con(PA) in this version has the named premises K and P. K specifies every register-command effect; P translates ordinary PA refutations into native refutations. They are premises of the released theorem, not silently accepted results.

The authoring agent checked the assembled version 1.0 mathematical argument and recorded its findings. The coordinating agent independently reconstructed the literal and checked all 6,776 finite window cases, 3,810 contracted edges and the 44,181-step blank startup. Those finite checks have been rerun from this repository's pinned inputs. The semantic negative controls reject a missing row, deleted halt, wrong selector operand, changed source edge and premature startup halt. This is not a new Lean verification, nor a claim of independent mathematical review of every manuscript passage.

The accepted policy is PRA for PA and stronger targets. Version 1.0 still states its internal arguments over PA; changing the policy is not a proof that PA can be replaced by PRA. Follow-up proof papers and a proposed version 2.0 are saved as working material under [pa184-20261127](../research-notes/pa184-20261127/). They do not change this frozen theorem or its review record.

## Reproduction

From the repository root, with Node 18 or later:

```sh
node machines/pa184/verify.cjs
node research-notes/pa184/construction/verify184.cjs upstream/jamesyc/BusyBeaver
node research-notes/pa184/construction/protocol-a/check-negative.cjs upstream/jamesyc/BusyBeaver
node evidence/check-tables.cjs
```

The independent run used Node v24.22.3. Only the exact files consumed by these checks are needed from the checkout-shaped upstream directory. The three original input hashes are in the inventory. The complete historical upstream project is pinned by its commit link.

The PDF was built from the frozen TeX using Tectonic, command `tectonic --keep-logs pa184.tex`, in its directory. It has 11 letter-size pages. All pages were rendered with Poppler; the contact sheet and the detailed bibliography/table page were visually inspected. Minor overfull-box warnings do not clip text. The TeX is unchanged by this layout review. Its log, PDF and hashes are included.

A Windows checkout initially converted LF input bytes to CRLF and the hash checks correctly rejected them. The source bytes were restored from Git, and `.gitattributes` now disables text conversion for archived evidence. All subsequent literal checks passed. This was a checkout packaging issue, not a change to a machine.

## Research snapshot

The [local archive manifest](../evidence/local-archive-manifest.json) lists saved research code, candidate tables, proof drafts, reports and agent notes with exact byte counts and SHA-256 hashes. Historical conclusions are retained alongside [current scope corrections](../research-notes/STATUS.md). Raw conversation exports, credentials and dependency/build trees are excluded. Four initially excluded research-data files were reviewed and recovered; the manifest retains both the initial exclusion and the recovery record.

The original user-supplied handoff ZIPs are retained under [handoffs](../handoffs/README.md). The two nf-interp uploads are byte-identical. These and the upstream portable certificates are evidence inputs, not additional proof acceptance.

Q218 retains its historical PRA evidence. No Q machine is certified for the current B = IΔ₀ + Ω₁ requirement. Three agents continue the proof compiler, blank-search construction and independent review. New checker or fixture results do not establish polynomial blank-search coverage.

No new upstream Lean build or portable-kernel replay is claimed by this import. No human labor-hour or per-artifact token accounting is inferred from the saved files.

On Windows, clone with Git's core.longpaths=true setting. Some preserved historical research paths exceed the default Windows path limit.

