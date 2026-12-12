# Reproducing the six comparisons

Use Python 3.10 or newer, with assertions enabled and original line endings preserved. Run the commands from this directory. Keep the external inputs outside this directory so the package manifest can detect extra files.

## Required inputs for the full replay

1. Download the [December 2 blank-tape packet](https://github.com/wlad-svennik/notes/blob/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181/NF_Machines_159_170_181_2026-12-02.zip) from [wlad-svennik/notes](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181). Extract the outer ZIP. Pass its `verification` directory as `--nf-dir`. Leave both inner ZIPs intact. The Counting and CS checkers verify these SHA-256 hashes before use.

   | Inner ZIP | SHA-256 |
   |---|---|
   | `NF_AxCount_170_Verification_2026-12-02.zip` | `252e28a8a59d7d24d864b379c4786fbd24128f7212636a30401b3a7c8bcd606d` |
   | `NF_CS_181_Verification_2026-12-02.zip` | `5779f6ba8cd76760fb54d363577d2400c52902a1e174cccb53e4c447fdf410a4` |

2. Obtain [maxilism’s Reinhardt directory](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones) from commit `105a508ab3e6a1fd0402020d864da0129cb0f91c` of `maxilism/busy-beaver-research`. Pass the directory containing `SHA256SUMS` as `--reinhardt-source`. Its manifest must have SHA-256 `8c71b4fdb79071ad58f500dcd5a1c74841126fa22cec70d8784eeb5d5f16e3c5`. The checker verifies the manifest and all its listed files.
3. The Zermelo check uses this repository's [Z219](../sat-z-update-20261128), [native decoder](../z-native-k-20261128), [diagonal](../z-diagonal-chang-20261127) and [power](../z-power-fold-20261127) directories. The default `--z-source` is the parent `research-notes` directory. For a separate copy, supply the corresponding [research-notes directory](https://github.com/elliotglazer/busy-beaver/tree/8263b906f9d1e445e74d833da4bb0e21b48c8865/research-notes).
4. The Berkeley and I₃ checks use the predecessor tables included in this packet. The optional [Lean algebra check](AUDIT.md#the-lean-check-for-i₃) runs separately.

## Commands

```sh
python -B verify_all.py --tables-only
python -B verify_all.py --nf-dir /path/to/verification --reinhardt-source /path/to/reinhardt-287-336-milestones
```

The first command needs no external inputs. The second runs predecessor code for CS, Reinhardt and Zermelo. It checks all six results against [replay.json](replay.json) and prints the report to standard output. These programs check finite computations. See [the audit](AUDIT.md) for the scope of the paper arguments.
