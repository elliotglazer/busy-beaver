# efa1922-efa-v5.0

This release gives a 1,922-state binary blank-tape machine M and a paper proof that EFA1 proves ordinary Con(EFA1) iff M has no full literal halting history. EFA1 is the specified binary-power presentation of elementary arithmetic with unrestricted first-order proofs and all parameterized bounded induction instances.

See the [complete 25-page proof](../machines/efa1922/efa1922-complete.pdf), [literal table](../machines/efa1922/efa1922.tm), [target](../machines/efa1922/PROJECT.md), [inventory](../machines/efa1922/INVENTORY.md), [findings](../machines/efa1922/FINDINGS.md), and [coordinator review](../evidence/direct-theory-review-20261127/ROOT-EFA1922-REVIEW.md).

The main saving over EFA1988 stores the fixed 23-bit goal in a 40-bit ROM initialization record, then executes it with the existing interpreter. Every subsequent dispatch skips that record before reading the user's selector, so the ordinary 61-clause calculus is unchanged. Six literal phrases and the resulting 121-instruction program yield 1,922 states. Both full-history witness maps retain elementary bounds.

Status follows [Protocol A edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md): tracked author paper verification, independent agent review and coordinator fresh replay. No Lean certification or independent human verification is claimed. The ordinary proof translators remain paper algorithms.

The [fresh replay](../evidence/efa1922-release-reproduction.json) passed all four commands and preserved all sixty pinned inputs. It checked every one of the 106,149,051 startup transitions, all 3,925 covered row equations, all 1,922 working images and the halt row. Semantic checks include twenty new initialization/skip cases. All 25 PDF pages were rendered and visually reviewed.

Follow the packet [README](../machines/efa1922/README.md), or run archive-tools/verify-efa1922-release.py with --source machines/efa1922 --node PATH_TO_NODE --work-root EXISTING_WRITABLE_DIRECTORY --out OUTPUT_JSON. The runner makes an isolated copy and verifies the frozen hashes after reproduction.

The table has 3,844 rows, start 0 and separate halt 1922. Its SHA256 is e9de5aaa6217c1b21e9153453be2c3ec2ca777e1cb9c03b1700b140bd45fc6bf. The [outer manifest](../evidence/efa1922-release-manifest.json) includes the saved optimization notes. Earlier releases remain intact. Historical EFA303's internal ordinary-consistency gap is not closed by this result. No minimality or global-record claim is made; the repository remains private.
