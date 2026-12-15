# Development branch archive

[Current proof](https://github.com/Rogerhu12/laver-reflection/tree/main) · [Verified theorem statements](https://github.com/Rogerhu12/laver-reflection/blob/b9118afb742abba25c895ef5695bf84f450e1b66/README.md) · [Verification run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49555749669)

This index preserves the 124 branch tips recorded on 15 December 2026
when the main branch pointed to [`1fbd0e180`](https://github.com/Rogerhu12/laver-reflection/tree/1fbd0e180485c0f1aedd02dd695f0eac4459e74d).
The [branch list](branches.tsv) gives the exact names and object IDs.
A value of 1 in `on_main` means that the commit was reachable from
that revision of the main branch.

The parents of this archive commit keep all 1,700 recorded commits
reachable, including 797 outside the proof and queue histories.
Some records contain early attempts or partial proofs. The archive
is separate from the verified Lean library.

## Inspecting a branch

Select a revision below to view its files on GitHub. With Git, fetch
the archive tag once and use the commit IDs in the index to inspect
individual revisions.

```sh
git fetch origin refs/tags/archive/branches-1fbd0e180:refs/tags/archive/branches-1fbd0e180
git show --stat 09597e9cbcc72655c5ccef2b72907c4d455b4bea
```

The two names `integration/H5` and `integration/h5` differ in case.
When restoring both on a case-insensitive filesystem, use distinct
local names or a repository with reftable storage.

## Main and queue

| Branch | Snapshot |
| --- | --- |
| `main` | [`1fbd0e180`](https://github.com/Rogerhu12/laver-reflection/tree/1fbd0e180485c0f1aedd02dd695f0eac4459e74d) |
| `queue` | [`b29cdfce5`](https://github.com/Rogerhu12/laver-reflection/tree/b29cdfce5f03ee0f1b875bc903946c1b2620eddc) |

## Branches included in main

| Branch | Snapshot |
| --- | --- |
| `checkpoints/TOP-2-20261214-1109` | [`cda07d039`](https://github.com/Rogerhu12/laver-reflection/tree/cda07d0396bb7a49292dcdcb5809121385b315ed) |
| `checkpoints/TOP-2-20261214-1146` | [`8ca0dbaae`](https://github.com/Rogerhu12/laver-reflection/tree/8ca0dbaae85da56e9db5b143f30372ff79c77174) |
| `checkpoints/TOP-2-20261214-1213` | [`e99cfa5fa`](https://github.com/Rogerhu12/laver-reflection/tree/e99cfa5fa9c7a39f04662ca67815107a80c6bbf7) |
| `integration/CHOICE` | [`d04d4c4ac`](https://github.com/Rogerhu12/laver-reflection/tree/d04d4c4aca2b8e6e1df1294b23c8d8fab78977e1) |
| `integration/CI-no-replay` | [`bbd3d1db3`](https://github.com/Rogerhu12/laver-reflection/tree/bbd3d1db31f505b567e38660caf3bd06e0637cff) |
| `integration/CI-ordered-build` | [`f1986b4db`](https://github.com/Rogerhu12/laver-reflection/tree/f1986b4dbfac5e75ba8b8d2d4d789e025a6617cd) |
| `integration/DESCENT` | [`fd2e61c23`](https://github.com/Rogerhu12/laver-reflection/tree/fd2e61c23c0ddd2de6c64c2c3ba533f832e6149e) |
| `integration/EXPORT` | [`922071976`](https://github.com/Rogerhu12/laver-reflection/tree/922071976fdb481c59868d4a6cec0fa21ae48c71) |
| `integration/H5` | [`c0fa98eca`](https://github.com/Rogerhu12/laver-reflection/tree/c0fa98ecafb8b86a062d563b7958b6f78b52e46d) |
| `integration/H6` | [`c114194d1`](https://github.com/Rogerhu12/laver-reflection/tree/c114194d12f381a9ce642f000d3fd6d35343a7fb) |
| `integration/IMPORT` | [`13ac0f037`](https://github.com/Rogerhu12/laver-reflection/tree/13ac0f0370309f486ba297420fd2c966704e5037) |
| `integration/JOIN` | [`3cecb526b`](https://github.com/Rogerhu12/laver-reflection/tree/3cecb526b2b0303063571662d493f2468d0f17c8) |
| `integration/JOIN-C2` | [`c515317a3`](https://github.com/Rogerhu12/laver-reflection/tree/c515317a30c139d62c2f309cc226e426d15f070f) |
| `integration/JOIN-C3` | [`ffcf15bd8`](https://github.com/Rogerhu12/laver-reflection/tree/ffcf15bd8a0d86e45961572c56e717aca014f47b) |
| `integration/JOIN-Consumers` | [`50238f23d`](https://github.com/Rogerhu12/laver-reflection/tree/50238f23db3f058386bd37feee61ae0d38ebcfb2) |
| `integration/JOIN-G3` | [`98e12dd50`](https://github.com/Rogerhu12/laver-reflection/tree/98e12dd503531fc2919022416ea5659f40b689f6) |
| `integration/JOIN-I3` | [`82b4ad372`](https://github.com/Rogerhu12/laver-reflection/tree/82b4ad372462b376775c2770078e6b0095566215) |
| `integration/JOIN-I4` | [`2d0de7856`](https://github.com/Rogerhu12/laver-reflection/tree/2d0de78569423a00dfd3fdffb5ef49c3679e873c) |
| `integration/JOIN-LA6` | [`ce52b9a65`](https://github.com/Rogerhu12/laver-reflection/tree/ce52b9a657019127d572333360875467938c6f71) |
| `integration/JOIN-LD` | [`80b53524d`](https://github.com/Rogerhu12/laver-reflection/tree/80b53524de2fdc34772378d0add41acae50c51de) |
| `integration/JOIN-LG2` | [`4f69b7527`](https://github.com/Rogerhu12/laver-reflection/tree/4f69b7527d02aa9a749ef59290195a072ed074cd) |
| `integration/JOIN-LV` | [`6a22ee0fb`](https://github.com/Rogerhu12/laver-reflection/tree/6a22ee0fbd97deaa59e73e5895e73a1dd43de2fa) |
| `integration/JOIN-LW` | [`177390bb5`](https://github.com/Rogerhu12/laver-reflection/tree/177390bb551439cc51b4604540b9fb647cb814cc) |
| `integration/JOIN-UG4` | [`6fafa3a60`](https://github.com/Rogerhu12/laver-reflection/tree/6fafa3a603e8e155d9eba6eea6c61208636e12af) |
| `integration/JOIN-UP1` | [`6db6f0e55`](https://github.com/Rogerhu12/laver-reflection/tree/6db6f0e555f5982e588619565a7702feba5c79e1) |
| `integration/L1` | [`82fd29113`](https://github.com/Rogerhu12/laver-reflection/tree/82fd2911367a69d23a86854907f6d778938924a1) |
| `integration/LA7` | [`3a28226b8`](https://github.com/Rogerhu12/laver-reflection/tree/3a28226b85243d99819b9c68763240a699f6b726) |
| `integration/PERIOD` | [`f593ffa9d`](https://github.com/Rogerhu12/laver-reflection/tree/f593ffa9d5a3f7b001e7c2e6bb5a8a46d707cccd) |
| `integration/SUPPLY` | [`c28bca648`](https://github.com/Rogerhu12/laver-reflection/tree/c28bca64892ab7a1ceb7cb9462b22888b868ab88) |
| `integration/SUPPLY-matrix` | [`a8762541a`](https://github.com/Rogerhu12/laver-reflection/tree/a8762541a2eef730a9e4de3ddb5f27a83379421a) |
| `integration/TOP-3-replacement` | [`c3e8659dd`](https://github.com/Rogerhu12/laver-reflection/tree/c3e8659dd2d26f9537323952b72c225f33f0edf5) |
| `integration/TOP-3-semantics` | [`ed9eb3d4f`](https://github.com/Rogerhu12/laver-reflection/tree/ed9eb3d4fb24fead016082bd04b7c5a9dc7bfb70) |
| `integration/TOPNEAR` | [`a141c687b`](https://github.com/Rogerhu12/laver-reflection/tree/a141c687b264240181e044ed092aecc7d573a6ab) |
| `integration/U1` | [`7bc3d0b16`](https://github.com/Rogerhu12/laver-reflection/tree/7bc3d0b16f01db23babab30b0497b2cf7e365f7b) |
| `integration/U1-link` | [`42536d212`](https://github.com/Rogerhu12/laver-reflection/tree/42536d2123338a8de9eb6e61413d1a98c6fdf62b) |
| `integration/h5` | [`6bf23b470`](https://github.com/Rogerhu12/laver-reflection/tree/6bf23b470f8fda93ab96ebad0519c010e22390a7) |
| `integration/pa-03` | [`37584b5ee`](https://github.com/Rogerhu12/laver-reflection/tree/37584b5ee3d4aba78c34836d506e184d25823ff2) |
| `integration/pa-05` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |
| `integration/pa-statement-01` | [`b9fc623a2`](https://github.com/Rogerhu12/laver-reflection/tree/b9fc623a2eb2458c051675e8aec1c9c41192e698) |
| `integration/readme-continuation` | [`936df827f`](https://github.com/Rogerhu12/laver-reflection/tree/936df827f0490d2cf418b4e236694b5ab66a7d8c) |
| `integration/verified-pa-01` | [`1629e3606`](https://github.com/Rogerhu12/laver-reflection/tree/1629e360610de4c22055edf120943a7df1e884dd) |
| `integration/verified-pa-02` | [`7630ac1ca`](https://github.com/Rogerhu12/laver-reflection/tree/7630ac1cadea2119782af68890b7e95ecd92763c) |
| `ltf/CHOICE` | [`d04d4c4ac`](https://github.com/Rogerhu12/laver-reflection/tree/d04d4c4aca2b8e6e1df1294b23c8d8fab78977e1) |
| `ltf/COLLAPSE` | [`ad459e906`](https://github.com/Rogerhu12/laver-reflection/tree/ad459e9068883d87d96ad5b4517afa39cf1a31b5) |
| `ltf/SMALL` | [`2219caa45`](https://github.com/Rogerhu12/laver-reflection/tree/2219caa4570f1f9ffc8ea9067cede3531fb540a4) |
| `ltf/WITNESS` | [`6926731eb`](https://github.com/Rogerhu12/laver-reflection/tree/6926731ebb6e6c55ca8f96cd2f54c6d120135933) |
| `ltf/a4` | [`aa3553fb7`](https://github.com/Rogerhu12/laver-reflection/tree/aa3553fb7db303382c4c91d55280bc705c6cd241) |
| `ltf/b2` | [`7630ac1ca`](https://github.com/Rogerhu12/laver-reflection/tree/7630ac1cadea2119782af68890b7e95ecd92763c) |
| `ltf/b4` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |
| `ltf/c3-next` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |
| `ltf/e3` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |
| `ltf/g2` | [`7630ac1ca`](https://github.com/Rogerhu12/laver-reflection/tree/7630ac1cadea2119782af68890b7e95ecd92763c) |
| `ltf/g3-fix` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |
| `ltf/h2` | [`7630ac1ca`](https://github.com/Rogerhu12/laver-reflection/tree/7630ac1cadea2119782af68890b7e95ecd92763c) |
| `ltf/i3` | [`5ef4d3f76`](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) |

## Other development histories

| Branch | Snapshot |
| --- | --- |
| `integration/A4` | [`d1d9be9ac`](https://github.com/Rogerhu12/laver-reflection/tree/d1d9be9ac63802128a4718062910372dbea09304) |
| `integration/B4` | [`ec5cb8de7`](https://github.com/Rogerhu12/laver-reflection/tree/ec5cb8de778af2acf7f5e01bf19f4af9866bc169) |
| `integration/C2` | [`d329d4397`](https://github.com/Rogerhu12/laver-reflection/tree/d329d4397116943228db316f1c66a8feecfe3868) |
| `integration/C3` | [`6987c1ca3`](https://github.com/Rogerhu12/laver-reflection/tree/6987c1ca3ab61158a6d7e76e63b2993763e77ae0) |
| `integration/D2` | [`6fa10deca`](https://github.com/Rogerhu12/laver-reflection/tree/6fa10decabe48756d2b71cc5496c438ff01a248c) |
| `integration/E3` | [`96b272090`](https://github.com/Rogerhu12/laver-reflection/tree/96b27209057d142e1ae0bfc2c7da300ba08e38ca) |
| `integration/F2` | [`f8d4f6e83`](https://github.com/Rogerhu12/laver-reflection/tree/f8d4f6e83e8b8cb3c3dcdb1221c5cf7efbe13e66) |
| `integration/G3` | [`7cf72f476`](https://github.com/Rogerhu12/laver-reflection/tree/7cf72f476bd7d2146007d28e8b76bdeced082e3d) |
| `integration/I3` | [`d43d8e6eb`](https://github.com/Rogerhu12/laver-reflection/tree/d43d8e6eb92977d8121ab0ee9826bf2580f18336) |
| `integration/I4` | [`8d19c9ea5`](https://github.com/Rogerhu12/laver-reflection/tree/8d19c9ea59fcaf95da067dd8a48dc04e52419e9d) |
| `integration/LA2` | [`39e319546`](https://github.com/Rogerhu12/laver-reflection/tree/39e3195468f2d36b21d61bfdaa9bd0952d91301a) |
| `integration/LA34` | [`f79a89795`](https://github.com/Rogerhu12/laver-reflection/tree/f79a897955d929c7401b4b01274b045bee817b79) |
| `integration/LA5` | [`958cad815`](https://github.com/Rogerhu12/laver-reflection/tree/958cad815272a71fe4be50fa81524641c2ada9a0) |
| `integration/LA6` | [`e339290e1`](https://github.com/Rogerhu12/laver-reflection/tree/e339290e139a6747c4efffee42cf43230d707e06) |
| `integration/LD` | [`a6b61bd2b`](https://github.com/Rogerhu12/laver-reflection/tree/a6b61bd2bb51c728185be92066c43acbc483e9de) |
| `integration/LG2` | [`ab22ecabb`](https://github.com/Rogerhu12/laver-reflection/tree/ab22ecabba259184b1e04eaeea00db0b6fb55b78) |
| `integration/LI` | [`81f9b2d76`](https://github.com/Rogerhu12/laver-reflection/tree/81f9b2d760005d110fd5799372f63d91ee5843be) |
| `integration/LT1` | [`7812e6ea7`](https://github.com/Rogerhu12/laver-reflection/tree/7812e6ea7bf1e33802ed0c8a44a91639ffe50949) |
| `integration/LT2` | [`305ab2b98`](https://github.com/Rogerhu12/laver-reflection/tree/305ab2b983a9ca804dd932028e35021e19992475) |
| `integration/LT3` | [`169bfd425`](https://github.com/Rogerhu12/laver-reflection/tree/169bfd425ca6a76fb59be700c77c13ab3a6c41a5) |
| `integration/LV` | [`09e375969`](https://github.com/Rogerhu12/laver-reflection/tree/09e375969fdb9abbca1de817606ffa7152fdfa75) |
| `integration/LW` | [`84cacc77f`](https://github.com/Rogerhu12/laver-reflection/tree/84cacc77f86c60b369c62f316a0b268e1728d861) |
| `integration/LZ` | [`566ab0977`](https://github.com/Rogerhu12/laver-reflection/tree/566ab0977d708f4e0b779f1618b6abcf1f6bba7f) |
| `integration/Q1-audit` | [`83e69ac5b`](https://github.com/Rogerhu12/laver-reflection/tree/83e69ac5b1f829e1851a7b2215f26fe133053743) |
| `integration/R1` | [`42f03ca6f`](https://github.com/Rogerhu12/laver-reflection/tree/42f03ca6f137f596122628cba15a422d2a54e14d) |
| `integration/R1-review` | [`a0b230c1c`](https://github.com/Rogerhu12/laver-reflection/tree/a0b230c1ca922d0117682aece451ce70a3ee77a8) |
| `integration/TOP` | [`65d0a6f0f`](https://github.com/Rogerhu12/laver-reflection/tree/65d0a6f0f481286d19464e531fd965a157650104) |
| `integration/TOP-2` | [`61b6939af`](https://github.com/Rogerhu12/laver-reflection/tree/61b6939af9562380e713b5bf91aa9540deddb448) |
| `integration/TOP-2-full-c147-1845` | [`2cb167ca4`](https://github.com/Rogerhu12/laver-reflection/tree/2cb167ca400e937212d54b9bcb27b37ee99fff9e) |
| `integration/TOP-2-joint-1825` | [`36cbc0c7f`](https://github.com/Rogerhu12/laver-reflection/tree/36cbc0c7f20d61fe2a879c987f46cf708562034c) |
| `integration/TOP-2-levels-1400` | [`d61bcea4c`](https://github.com/Rogerhu12/laver-reflection/tree/d61bcea4c4aaeb739ae15328f72880f4ab2587ba) |
| `integration/TOP-2-matrix-1815` | [`6fe7effb7`](https://github.com/Rogerhu12/laver-reflection/tree/6fe7effb70ee27ea42223d334dce63467b08dafe) |
| `integration/TOP-2-records-1149` | [`05145e9b6`](https://github.com/Rogerhu12/laver-reflection/tree/05145e9b6997c20459d4bcaeda28087d08180278) |
| `integration/TOP-2-seven-1415` | [`9cc559c97`](https://github.com/Rogerhu12/laver-reflection/tree/9cc559c977281e46972a06e836bb5c3bc35d62a1) |
| `integration/TOP-3` | [`840e6cd5c`](https://github.com/Rogerhu12/laver-reflection/tree/840e6cd5c16bd674695e3455b2cf1b09cf3b7232) |
| `integration/TOP-3-finite` | [`6b1a8164e`](https://github.com/Rogerhu12/laver-reflection/tree/6b1a8164ea01151b3876f69c804c5a5136eb8e18) |
| `integration/TOP-3-graded` | [`c5015b776`](https://github.com/Rogerhu12/laver-reflection/tree/c5015b776ecca9df0f5a56c380a1b0fb9f7e4ba8) |
| `integration/TOP-3-host` | [`0907ed2d5`](https://github.com/Rogerhu12/laver-reflection/tree/0907ed2d5d543abb0e885eeee03199d0ba546fa7) |
| `integration/TOP-3-internal` | [`e71dd8fe0`](https://github.com/Rogerhu12/laver-reflection/tree/e71dd8fe0ab287ded531910a9ff78be090c17428) |
| `integration/TRACE` | [`210d82bd7`](https://github.com/Rogerhu12/laver-reflection/tree/210d82bd7a6b1dcc67f49399e7da5a799b3b2f86) |
| `integration/UD1` | [`72f9ff54a`](https://github.com/Rogerhu12/laver-reflection/tree/72f9ff54a81639935b79af3d72a91a8eb2420988) |
| `integration/UG1` | [`28aa194e0`](https://github.com/Rogerhu12/laver-reflection/tree/28aa194e029615370bb2734a3170a8d1c34b5162) |
| `integration/UG2` | [`397604225`](https://github.com/Rogerhu12/laver-reflection/tree/397604225043bf3e7de2b6cacdf4ff0fc9874423) |
| `integration/UG3` | [`8ebdf475c`](https://github.com/Rogerhu12/laver-reflection/tree/8ebdf475c3a1d1c9701ee675a22ec2487415f2dd) |
| `integration/UG4` | [`05ca8805d`](https://github.com/Rogerhu12/laver-reflection/tree/05ca8805dd34eaee5a2a7dce16b8274a8e4117f5) |
| `integration/UP1` | [`727a50168`](https://github.com/Rogerhu12/laver-reflection/tree/727a50168f89b5bc005d628afb3dab8902b1d480) |
| `integration/d-02` | [`e217303de`](https://github.com/Rogerhu12/laver-reflection/tree/e217303ded379304fcfc92c476f6b757d220343c) |
| `integration/default-limits` | [`0681ae2b1`](https://github.com/Rogerhu12/laver-reflection/tree/0681ae2b19d6f61354c5bb90c30b68da095392da) |
| `integration/e-02` | [`b009061d2`](https://github.com/Rogerhu12/laver-reflection/tree/b009061d218f4a9a3afa6bea9a8c0706273dc3f6) |
| `integration/f-02` | [`a137d2fb6`](https://github.com/Rogerhu12/laver-reflection/tree/a137d2fb69353ee7c39179fb288b59e98e5bd4fc) |
| `integration/f-03` | [`6b716a6bb`](https://github.com/Rogerhu12/laver-reflection/tree/6b716a6bb97bf1ea80ec5620337f7e763b2cf685) |
| `integration/h-04` | [`57214ca6a`](https://github.com/Rogerhu12/laver-reflection/tree/57214ca6a4ebd547fb32450a1e189f32288c3f2e) |
| `integration/pa-04` | [`f1556be6f`](https://github.com/Rogerhu12/laver-reflection/tree/f1556be6f760788863ddd7408d511093153e8cb4) |
| `ltf/TRANSFER` | [`e628d374a`](https://github.com/Rogerhu12/laver-reflection/tree/e628d374ae2ebe3d67942d93730a7caab932fa36) |
| `ltf/a` | [`159a83075`](https://github.com/Rogerhu12/laver-reflection/tree/159a83075d9b59ee5cc0df84d9cb73956487d15f) |
| `ltf/b` | [`ba696f7a9`](https://github.com/Rogerhu12/laver-reflection/tree/ba696f7a9553909d5739a23e9eb47b0110d0d9df) |
| `ltf/b3` | [`d8d6a52e2`](https://github.com/Rogerhu12/laver-reflection/tree/d8d6a52e23f127d5af602c05d02288278c36a503) |
| `ltf/c` | [`f4cf08121`](https://github.com/Rogerhu12/laver-reflection/tree/f4cf081211dec03166d7cb5952e3990247cad5c1) |
| `ltf/c2-fix` | [`4d0510aa1`](https://github.com/Rogerhu12/laver-reflection/tree/4d0510aa1bb8f03bdbd2d14a2a513a27044db910) |
| `ltf/d` | [`d0e0cb7f1`](https://github.com/Rogerhu12/laver-reflection/tree/d0e0cb7f1b0da70d2777585e29d2a18fb8d22dc8) |
| `ltf/d-next` | [`6d13d1293`](https://github.com/Rogerhu12/laver-reflection/tree/6d13d129377565c1699584f5f28285447b83f899) |
| `ltf/e` | [`213ba2db3`](https://github.com/Rogerhu12/laver-reflection/tree/213ba2db3e30aabcd34047023319ef3228f5ae39) |
| `ltf/f` | [`59b084660`](https://github.com/Rogerhu12/laver-reflection/tree/59b084660188c40a42e739bf1d6f3ccb58b47d93) |
| `ltf/f-next` | [`6b716a6bb`](https://github.com/Rogerhu12/laver-reflection/tree/6b716a6bb97bf1ea80ec5620337f7e763b2cf685) |
| `ltf/g` | [`177dfd642`](https://github.com/Rogerhu12/laver-reflection/tree/177dfd64200a1ef087f94ca8d377f0b360368081) |
| `ltf/h` | [`246e8c75d`](https://github.com/Rogerhu12/laver-reflection/tree/246e8c75d12cd429025ec92bb1c39270a1531f0c) |
| `ltf/i` | [`8899ad1b6`](https://github.com/Rogerhu12/laver-reflection/tree/8899ad1b6acf69d54b33d54822cf7c2ca99f4693) |
