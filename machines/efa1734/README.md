# EFA1734

In EFA, ordinary Con(EFA) is equivalent to full blank-tape nonhalting of this [1,734-state two-symbol machine](efa1734.tm). Swapping the addresses of instructions 25 and 26 improved the quotient by three states. Every successor still reaches the same instruction. The two executions may write different address bits but have the same halt time.

[Proof](EFA1734-TRANSFER.md) Â· [Full manuscript](efa1734.pdf) Â· [All 168 trial counts](search.ndjson) Â· [Literal row checker](check1734.mjs)

The coordinator reproduced the literal table, the quotient map and all 3,530 covered rows. Run node verify.mjs, node check1734.mjs and node semantic.mjs in this directory with the LAYOUT environment variable unset. The table SHA-256 is 25e99fe74885fd86c73cbe170c5e5e1ccf64771c42295d6a91d98b11d3129b0c.
