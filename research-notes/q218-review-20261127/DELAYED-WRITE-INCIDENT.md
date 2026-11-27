# Frozen reverse note: delayed-write incident

27 November 2026. Root's archive verification detected that DIRECT-B-REVERSE-REPAIR.md no longer matched the accepted v5 pin.

Accepted file: 11,729 bytes, SHA256 ca5fa3c920ab9bf28fb990d2c8cfc1f0a53a7155805d0e94366a3c8075d97b1c.
Unexpected variant: 14,671 bytes, SHA256 5bb89a3343c0458fc9b89d6fe1ed38848d5e4882e83c516e348070b0b5285876.

The unexpected content matches the longer draft submitted earlier through apply_patch. That tool call first remained running and its later wait reported "aborted before dispatch". A subsequent exact-path read found the file absent. I then saved the shorter accepted content by scoped PowerShell WriteAllText, read/hash-checked it, and froze it. The longer draft nevertheless appeared later. Its preserved last-write time was 2026-11-27T11:53:55.5337755Z. This evidence identifies a delayed earlier mutation as the cause; the tool's aborted status did not guarantee that its queued filesystem effect had been cancelled.

Before restoration I copied the unexpected bytes, without modification, to DIRECT-B-REVERSE-REPAIR-delayed-draft.md. It is historical unaccepted draft evidence. The accepted content was restored from the exact functions-session string used for its original save. The restoration verified the expected ca5 hash and 11,729-byte size. Its write time was 2026-11-27T11:56:38.7831860Z. No accepted manifest pin was replaced.

The longer draft gives the same proposed raw-native-to-B route, in expanded prose. It predates the accepted version's explicit paragraph distinguishing this raw-code decoder from the separately reread Horn-DAG game bridge. It also lacks that later bridge rereview status. Its presence must not be taken as a new independent acceptance or source revision.

All future notes on this lane are additive. No currently active tool call targets the accepted reverse filename. Root was informed of the preservation, restoration and both exact hashes. The v5 manifest must be checked again before archival; this incident is recorded separately rather than weakening its byte identity requirement.
