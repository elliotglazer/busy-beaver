# Z2364 independent row-mask reconstruction

The reconstructed mask agrees with the frozen generator at all 5,606 row positions. Exactly 4,760 are covered. The mask contains one byte per raw read row in state/read-symbol order, with value 0 or 1. Its SHA-256 is 131dd3fb046bd822197a9b956772c34674e4acad1c9ffd32a30c13ffb08064ee.

Run `node check-z.mjs` and then `node compare.mjs`. The first command computes the raw table from the pinned source, independently parses the published 2,364-state table, and checks its action under the proposed state map at every replayed physical transition. It writes independent-mask.bin before any call to the release mask generator. The second command reconstructs the release mask and tests equality at every index. Both commands completed with Node v24.22.3.

The first command checked the entire 1,077,965-step blank startup, its exact postcondition, two boot steps, 48,384 complete scratch emissions, 367 valid returns and 960 wide-symbol cases with independent tape sets and explicit read windows. Distinct raw rows by phase were 2,323 for startup and boot, 1,284 for emissions, 697 for returns and 456 for the core. All 2,364 working image classes occur and exactly one covered raw row enters halt. The check is independent of the release cover and folding implementations. It shares the fixed ordinary rule specification, header compiler and loader.

The release literal digest is 0c8fcb607b6bd079ebcc7c3633c26190a2bbbe90f5a19f13f550a72c5ed87e38. The map digest is 5aa63d073aa7ba7ff75ca0113a3cc3b2b0d3b23e4e4a09381020e3d2dc9663fa. receipt.json records the complete source pins. This check concerns the finite projection. The uniform stack-frame induction and ordinary proof transformations are addressed by the separately reviewed manuscript.
