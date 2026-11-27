## Update: public 197 release includes the 198-state predecessor

A subsequent live GitHub API check found counting197, published
2026-11-19T15:18:06Z. This supersedes the earlier absence finding below.
The tag points to commit 43ba3de7c0ffde7206f8783a313c2e52dd7a7292.
Release assets are separately pinned by their SHA-256 values.

Release: https://github.com/wlad-svennik/notes/releases/tag/counting197
Table: https://github.com/wlad-svennik/notes/releases/download/counting197/NF_AxCount_197.tm
Archive: https://github.com/wlad-svennik/notes/releases/download/counting197/NF_AxCount_197_Verification.zip

The archive contains NF_AxCount_197/reference/counting198.tm and its source
sites. Independently counted 198 working states and 396 transitions in that
reference. Its SHA-256 is
671b693d56201ba63af5af7709a2d8ce6b678494c4ca17d60a5889a5cf18067a.
The public 197 table independently has 197 working states, 394 distinct
state-symbol rows, and a separate halt target. Table SHA-256:
448a5bae32b8f0dc82f74f54cc5a2f56deb67e1bb19e3298ada0c6f97478cda9.
Archive SHA-256:
20f982dd9fcd17e5257c874620912c782d3b4a55ccf9ba4a1c02d7bdc4ac8e30.
Both downloads match GitHub's published digests.

The README says the reduction removes a return jump after modus ponens and
allows an extra stack-to-cache pop. Proof-word translation inserts a zero
below MP premises to preserve conclusions. It claims equivalence of buildable
conclusions with 198 and 199, a literal-machine halting/derivability theorem,
and 82,632 full-tape test fixtures. It reports eleven native-evaluator finite
checks in the literal-machine theorem. These are source claims, not a fresh
independent acceptance of the ordinary NF+AxCount consistency comparison.
Only table syntax/counts, downloaded hashes, and archive contents were checked
in this location follow-up. No Lean build or downloaded code was executed.

# Location check for the announced 198-state NF+AxCount machine

Public GitHub check on 19 November 2026. The user's screenshot says that
svennik-alt-account found a 198-state machine for NF+AxCount. The screenshot
does not contain a table, commit, repository link or verification artifact.

The public repository is https://github.com/wlad-svennik/notes . Direct GitHub
API reads found only branch main, at commit
43ba3de7c0ffde7206f8783a313c2e52dd7a7292. Its latest reported push was
2026-11-19T13:40:38Z. The account's public repository inventory did not contain
another relevant repository, and its public gist list was empty.

The newest relevant public release was counting200, published at
2026-11-19T13:40:39Z, with its tag pointing to the same commit:

- Release: https://github.com/wlad-svennik/notes/releases/tag/counting200
- Table: https://github.com/wlad-svennik/notes/releases/download/counting200/NF_AxCount_200.tm
- Verification: https://github.com/wlad-svennik/notes/releases/download/counting200/NF_AxCount_200_Verification.zip

Its description claims 200 working states, 400 rows, blank-tape halting iff
the original ten-row calculus derives numeral 3, and blank-halting equivalence
with the archived 201-state machine. It explicitly reports a native_decide
dependency for one finite carry check. These are release claims, not an
independent acceptance of the complete consistency calibration.

The downloaded verification archive matched the release SHA256 exactly:
e30ab019ac471059efc5d69dc0e153fd0d1d9b3c1beece5d946427aedc5eff6c.
Its README and reconstruction script say that reordering the nine nonlogical
rows replaces 38 decoder states with 37, preserving the 3,446 source sites.
The archive has not been executed or treated as a proof of the new 198 claim.

The older c0-198 directory is a different construction. Its README calibrates
the tables to C0, with bounds between NF and NFU+Infinity. It is not the newly
announced NF+AxCount machine merely because its state count is also 198.

No 198-state NF+AxCount artifact was found in the checked public branch,
release inventory or file tree. A not-yet-uploaded successor is a plausible
explanation, not an established fact. No author was contacted.
