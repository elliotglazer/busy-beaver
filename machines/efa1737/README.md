# EFA1737

EFA proves ordinary Con(EFA) equivalent to full blank-tape nonhalting of the [1,737-state machine](efa1737.tm). The 1,764-state parent admits every scratch address when checking its emitters. Away from the start emitter, only predecessor instruction addresses can occur. Restricting to those inputs preserves every run from blank and allows a smaller quotient.

[Transfer proof](EFA1737-TRANSFER.md) · [Full manuscript](efa1737.pdf) · [Parent machine and review](../efa1764/README.md)

The coordinator checked the changed predecessor test, reproduced the winning quotient and ran the independent verifier on the printed table. It checked 3,530 covered rows, including the single transition to halt. Run `node verify.mjs` and `node check1737.mjs` from here. The original search tried 50 seeds. This is a paper verification. The table hash is c27e241d46461e0efde8b9ae55b033228cf34e84f0d7eb6ff9a46a8c8b75f279.
