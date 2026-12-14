# Exact candidate source checkpoint

These new source modules are unaccepted until the entire candidate passes.

- LanguageUniform.lean: 1284f351aa553a753f9cdb79a6f548f2a9383c77
- LanguageFixed.lean: efd61917b97a52422307f1c3bde20bf1a14415e3
- BranchInductive.lean: d3fcedf61d3f2d36eb9322e868cf99838ab43291
- BranchLeastWell.lean: 05f7c833bf1262ebd4badcf959f12440c37a0bb6
- BranchLeastOrdinal.lean: 4f921beff7fb77ff8923662acef86db02d7c5dbd
- LanguageChosen.lean: 70e0677cfc2088f26a4cf61adb7bfa8d6703f827
- LanguageLeastRank.lean: 939742bff315f23b472909b47c6a475500ffe68a
- LanguageBase.lean: 0f365c4be6cbfdb333d4c90f4abccdf1dcdb6dbf
- BranchLeastOmega.lean: 14b4237da524bbf00790dc193a61b396fa438a4e
- LanguageLeastOmega.lean: 0c141600a51c1cd9cda7124eac9cca330672e00e
- BranchJointExtra.lean: 9c61963626d21555db1721d4930419fe5652ec0d
- BranchFullBlocks.lean: 2f8b7c3eb4750e621a95b570d01f78213f0ba4d9
- BranchFullOrdinal.lean: ef764d54db0240b5bc9d8797e7709bd02c8e96a2
- BranchFullRise.lean: 46ee152b9b72482d81fe91f37ae84a9299248311
- BranchFullChain.lean: 4080cabc689754198d4c1a52da252c92e3d8897f
- LanguageBlocks.lean: cd8c0c80888b24d043200f408746bd5746a9232d
- LanguageNested.lean: 745b0428cb97e7e6324e4363571c4878a93a7202
- LanguagePathLow.lean: 039d7d674d193b5878463c582e19450c3bb0123c
- LanguagePathMove.lean: 2d52feb3b3cbd0c384365734b4c4d36f877bf881
- LanguagePathFound.lean: eebd2351148a1c3c0c4a2d797f2b1c48ef754b5e
- LanguagePathCommand.lean: 130618cfde671b26a2f75830f31465f4676a11bd
- BranchTwo.lean: e5c6b161e8625c4f415113adfe5d087c0dad48f1
- BranchTwoHistory.lean: f2b677bcca7605a8ec970ab9df1ad0d9da568a8f
- LanguageTwo.lean: 43012d6fd7e9423647fbd5e6da0082d3c52713bd

BranchColumns and BranchLeastStage are exact accepted4a22e8c sources with the namespace fixes. The other seven primary modules inherit their accepted proofs, but their full joint tree still needs its own gates. Older Full dependency sources and repairs are retained in Git atce354530e9e1590c006d626fa448d6bc73a93909. Other raw development notes are at primary4b500e0aad088bbc41500a28d8591ba2ad690ba0, LTF/TOP2/drafts; they are not accepted modules here.

## Same-trial extensional front: pending exact CI

Required43-file candidate; read and independently reviewed. Acceptance
is not inherited from7d7b705. All exact gates remain.

| Module | Draft blob |
| --- | --- |
| BranchCollect | 3f10223c39752f2802be82d2ec12b566e3634b1a |
| LanguageGatherTrack | 18ca5101c2945edf3348da2ddf29215fdd4a11aa |
| LanguageGatherReturn | 8a3dcb1e56fd7a9b2a9644bc224e2a8092d16691 |
| LanguageGatherInstall | 99fa7c6f35c331c69f790e87d7ba00600772142c |
| LanguageGatherCommand | e0020c9d60a81cbf51081f7c311f8a4bb697e08d |
| LanguagePowerEdge | 43e1114085177fd5922900dedddf8e64c467a692 |
| LanguagePowerLink | b0665056e86a8ff543b9a70d0f200bbc00d841a7 |
| LanguagePowerFree | 77a617ba72ca97527ea25c97bae0897d486a3928 |
| LanguagePowerBinary | f71ef5718e9f0aaf2577204ad873f13557ac201f |
| LanguagePowerBridge | 0456a1dc03619e335e9bb83ced94571be8d8b1dc |
| BranchMerge | bd06b9b561d14567f66ca7e724d513429212eefb |
| BranchMergeFormula | e3e4c50701abe294c3c0409b5e973b81cc954b65 |
| BranchMergeCuts | df053534088681fb70cdf89e385220a593ff9a99 |
| BranchMergeWorld | c52408a7134c8eca0b736e4e70e1515c14515411 |
| BranchMergeRows | 8fd9bdb241bc79e63061b7d6982f0a526a3f857b |
| BranchMergePull | 278f6b746917aea9c1d7706519609c2f15a274ad |
| BranchMergeSeparation | abd775444ee6b9deb5036eca48d0c8f2fc76e03c |
| LanguageMergeRead | d6ca06620c28d602a3b3adeb92d14fae9a7c2381 |
| LanguageMergeStream | df08fb0a6c885dbff1c83c5aff7848f20888033b |
| LanguageMergeStart | aab1388ec2df79a8529f28383cba7b20e8e10323 |
| LanguageMergeSelect | 30a28e5e36389fe596b5bab3c97164bfc057aafc |
| BranchMergeCollect | 589d255666d705a3f0117c0c35da0cf012f4f0a8 |
| LanguageGatherPaid | 29664eea21306278cfacd8fc16a4a97d274042f8 |
| LanguageGatherList | 45fa4ad980976502b1be3dd91632ab90ec22c83b |
| LanguagePowerCarry | 6f5ef1a9b9f056e0d613680cee055ed685979734 |
| LanguagePowerCompare | 7aa1f2a000ba9b8c5b3d296d9df4503478dc7c88 |
| LanguagePowerWatch | daf532e0f65e6a2735da36915cd93a2266f3e529 |
| LanguagePowerLogic | f016c03c6c1da17d63cef616062905409cb153d0 |
| BranchPower | ad6c0a191f4e14955282adec29c9d86bba88441b |
| BranchGrowBound | c3f68e7ff933ae7de4f326bc1c7f4a10d761a3b4 |
| BranchGrowWell | bd637797da2605fc32b33f634cfea73678c59a6c |
| BranchGrowOrder | 2dfa1fc83b6e4b84d5e1e2b6dd6cbb059d53bbbf |
| BranchGrowTick | 0a02b53428e6fb81ae287850fd8ac1caf2b331f8 |
| BranchGrowFormula | e72601767f958bdd2979057acf0d85c72e22ca2d |
| BranchGrowInfinity | 5273ab0690e111265537925d72746a1e7a8385e7 |
| BranchGrowLimit | d8d10cb8b40745ca9d5e9cfe009d4bd7eae78396 |
| BranchGrowUpper | 21a4912bb06a529f2e1fee6a6c2ab89add790b28 |
| LanguagePowerReject | cba98a831b3224053c4e46dc6755becd1a5287e6 |
| LanguagePowerInstall | 3467fa0c56b861f3e05672ad65a00fedfefaf611 |
| LanguagePowerCommand | 5077996fad3271266de5f262d8d63bb5b8540558 |
| LanguagePowerPaid | de061bc8581cb12ed87fa87a6c01d2618c952747 |
| LanguageMergeSupply | 313b844dd3e9ea960ec802bde278568d3b569083 |
| LanguageMergeFront | c1c8c3a534a71efa14378f49e3111d53957b11de |

### Minimal repairs after run49384364745

- BranchMerge: 684a2aefd57d87962453186a2244518931d52ada
- LanguageGatherInstall: d3aa772f1779e95e31c67cf052c2858ed0149c96
- LanguagePowerInstall: e1f0120caff69e71725770aa8e6aff67b94754e0

### Exact original-context adapter and default-budget repairs

- LanguageGatherPaid: dc53fd9c29acc72e373ba1add2020932df93db31
- LanguagePowerPaid: afe240d9e7d8f1c466fac949e54f168068604918
- BranchMergeCuts: 20de1aec37d5c00d880cd58fb75ae35691d22888
- BranchGrowLimit: 841f9102be824cd3dff4eddfb9660d4159be55b8
- LanguageMergeStream: 7986138020fbed854b5283b81c5b8595809b68c2
- LanguageMergeStart: 0382f41d18fa84ac3d25f5255e4d2f07090ef701
- LanguageMergeSupply: 207e3652b7549b6c4a7e4eafda36e77846a5f492
- LanguageMergeFront: 0f8a879b856673af9c6bff8e2d2a1fe1b87ec328
- LanguageMergeReady: 3429d5fb3e3a2eb65badb402ce19d7c5596dcaba
- LanguageMergeWidth: f29d3c9bb17b5c880e396dde0de2e6b2cc819e3c
- LanguageMergeOriginal: 4a0f298b5a84b179f5a3d3432a9b9e42ecc5fe8b
- LanguageMergeLive: 79f45dcbeccd04538674801069e259b7b05b747c
- LanguageMergeIdle: c30e383a0c2057b4b5791aef83d02bf9de0e9efc
- LanguageMergeTests: 50940d088b0c3de05e9f9df2e02461a4784d4e78
- LanguageMergeTop: 3326c84931b9741774b0885dbf3992a960d7dc69

### Further default-budget repairs

- BranchMergeCuts: 5bb9d66e2cbb4b1d70c690bcbb9a16c472bbfcd1
- BranchGrowUpper: c0c2b4c12813973135ac2636af34669baffe29f2
- LanguagePowerPaid: d6f10b915d5898c021c4334c9d7ae38fced2d815
