# Transition tables for the ordinary BB bounds

The [proof index](ordinary-bounds-12674.md) identifies the theories. Run `python check-ordinary-table.py K FILE` with the [checker](check-ordinary-table.py), number of working states and original table. Hashes use LF line endings with one final newline. The checker requires exactly one action at each state and input symbol and targets in range. For a compact table, --- enters halt and its final write and direction are immaterial. Start in state zero at position zero on blank tape, with right positive. State, head and number of ones are recorded after the specified number of transitions. The boot checks test the file and conventions. No finite prefix establishes nonhalting.

The external files are Chang's [451](https://github.com/jamesyc/BusyBeaver/blob/e8013f2f3288098361f53018b7e8e576ac9b1f9b/I0-451/data/zf-berkeley-451.tm), [469](https://github.com/jamesyc/BusyBeaver/blob/e8013f2f3288098361f53018b7e8e576ac9b1f9b/I0-469/data/zfc-i0-direct-469.tm) and [276](https://github.com/jamesyc/BusyBeaver/blob/5a58ed23d817e2ba28cb8ed06647ce66de36041e/I3-276/data/i3-276.tm), maxilism's [287](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones/nodc/reinhardt_nodc_con.tbl), [336](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/reinhardt-287-336-milestones/dc/reinhardt_dc_con.tbl), [339](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-0sharp-339-milestone/zfc_0sharp.tbl), and the [December 2 NF package](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181) files NF_AxCount_170.tm and NF_CS_181.tm. All other files are in this repository.

| States | Table SHA-256 | Halt entries | Steps | State | Head | Ones |
|---:|---|---:|---:|---:|---:|---:|
| 132 | cf49ff23ec42526ffe76bb779047ddd160eb9d2e1b48f455630613cfe8a8fe2d | 1 | 10000 | 29 | 0 | 84 |
| 141 | 36bbf32dcec2126cd398d9561b9457bd2b8a376573998975f1cc0f4bab58e29a | 1 | 10000 | 6 | -76 | 76 |
| 159 | bfec5b87c5c032dc3719e5a656cbe073f411dd2d79c97b58a7c9ab1300a71a16 | 1 | 10000 | 29 | -12 | 74 |
| 170 | d6d410ddbe5e8f9c286a2c3f98792aaf5e4587b9aee7127f0a8528f3733488bd | 1 | 64169 | 168 | -7 | 192 |
| 181 | 6b2980b2764d491e4adb216b6d56c2a891bbffdb2d76b7e97cdb81fb8e9b7fd4 | 2 | 11137 | 180 | -7 | 63 |
| 187 | 58241af4b9ce93fb5c01c47ecd6df519cf1fbdb6efd9b4f5d0195213efb2785f | 1 | 10000 | 112 | -80 | 81 |
| 219 | 4d9b74cb77d27b5dd71482c9c21230d17e9a9e46e4e104d42122b196b70a3f0a | 1 | 10000 | 126 | -70 | 81 |
| 235 | 1fe712d15d70f49bf078e287975408f1b7feb65e75ba33e97cec60ab13534b31 | 1 | 10000 | 16 | 18 | 37 |
| 245 | da8c7994297749e57ed9e5ed12824bcc788863081d41d202a6271ba26b6e1582 | 1 | 10000 | 123 | -70 | 81 |
| 276 | fcf17b455fb6519203d210b02cb38a99b662dcdf73b73e59be767e503133b663 | 1 | 106890 | 78 | 8 | 215 |
| 287 | 4d5370f9c5a24fa9f8c56e74c3ec33dd0cfbecad335c9d3bb1ac02c9d8d5173a | 1 | 71879 | 36 | -3 | 197 |
| 305 | fecb3e569f711593f5adc93ab5eac585acd5e44d8cb6a4158d8d8bec46c84aa5 | 1 | 10000 | 4 | 6 | 36 |
| 315 | 082472ef025b46bc0bc94b961badff30689a1584464855238adc5811b0f0219d | 1 | 10000 | 4 | 130 | 78 |
| 336 | 09a86269493b24dc9adc971ee214b2705b398559c9b4a4fffb696d4b537e3bde | 1 | 71879 | 36 | -3 | 197 |
| 339 | 2391cc8e4a500c4c4299921180f02805c455c75aba3a9402446cff0d15ef5c4b | 1 | 71839 | 36 | -3 | 197 |
| 350 | c556dd77c88f99e1a28b834ca1973fbf7ab15da861036cdc965c6b36ba13dd04 | 1 | 10000 | 103 | -70 | 81 |
| 352 | 8e50c6849d872092c40ba3121c35a7003c69bca13831a8ffc5bc582b59d8ae7a | 1 | 10000 | 4 | 130 | 78 |
| 354 | 2de676f95a2c4c19f242b86023a2eb78ef51b6e9ef8c4dc15844d0473451d307 | 1 | 10000 | 4 | 130 | 78 |
| 411 | 98a2c653d9a6233ab59fe71720b44ed7d466cbcaf6f078b76545fd52242671bc | 1 | 10000 | 4 | 130 | 78 |
| 450 | 5b99b7268c54334a89125f6d2bd254b4e2cf9dd6fea8cd2ed1f10f9928bb974d | 1 | 10000 | 4 | 130 | 78 |
| 451 | 034c26fb655f32123c516bfab93be38d5e055415058eb29e856c4c9a80e74d64 | 1 | 10000 | 4 | 130 | 78 |
| 469 | 5dc7e6c0cc4091f0f3d8b192ec56c883cd720a71351e535c734ecb03e897a9ff | 1 | 39753 | 7 | -19 | 203 |
| 516 | 83ab7ee43fb72eb77aceae0b70019e75d1544c12ac42609b6ae49c0ad14e5b26 | 1 | 10000 | 4 | 130 | 78 |

At 181 there is no incoming transition to state zero. Its halt on one is unreachable on blank input. A first halt must use state 49 on zero.
