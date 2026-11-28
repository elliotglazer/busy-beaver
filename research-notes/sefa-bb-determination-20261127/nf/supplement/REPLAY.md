# Replaying the NF173 source supplement outside the project

Place compare_sources.py and check_suffix.py in one directory. Save the following three public archives under the local names shown. No extraction or Python dependencies beyond the standard library are needed.

| Local name | SHA-256 | Pinned download |
| --- | --- | --- |
| NF173_Portable_Verification.zip | 7395a3beec371b0970c872ec224c70422183d4c3351eb8c60e4cd66c3fdc8200 | [NF173](https://raw.githubusercontent.com/wlad-svennik/notes/531645423e75a85b9af277d36672674fbf265dc6/nf-bb173/NF173_Portable_Verification.zip) |
| upstream177.zip | 84bd445c12bd6aedb532304fb0359b4497d0a96f38c4b6a7fccdceb2bb83f994 | [NF177](https://raw.githubusercontent.com/wlad-svennik/notes/f0932889d316cf35e20297538939e13e5aefd693/nf-bb177/NF_177_Verification.zip) |
| upstream181.zip | ed694fe1be7fc540c8e6248e7caba3d3c7cba24de7837648c65fa31f120be3b1 | [NF181](https://raw.githubusercontent.com/wlad-svennik/notes/261601a9e9998a7b9bf3096ee4589dfda166274b/nf-bb181/NF181_verification.zip) |

Run python compare_sources.py, then python check_suffix.py. The first checks all 2,430 direct suffix leaves and their signed successors plus the byte identity with the NF174 source. The second symbolically reconstructs all seven suffix rows. For the separate clock check the bundled archive contains machine/traces.gz; its 3,932 twelve-entry affine clocks have constants 24 through 1,361 and variable coefficients 0 through 20. The independently run cross-machine clock and marker replay is preserved in the AxCount182 review.
