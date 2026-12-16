# Local verification · 16 December 2026

Lean 4.35.0 on Linux built the statement and proof targets (module-system
port) with the pinned Mathlib cache. `lake build` completed successfully
(9,091 jobs). Warnings were style diagnostics and the twelve intentional
statement holes in `Challenge.lean`.

## Axiom audit

A file importing `Main` ran `#print axioms` on each of the twelve theorems.

```text
'GmmDirectSum.direct_sum_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.dim_lift_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.seed_2d_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.seed_2d_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.seed_2d_k5' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_even_dim_7_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_odd_dim_7_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_even_dim_20_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_3d_k5_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_4d_k5_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_4d_k6_49' depends on axioms: [propext, Classical.choice, Quot.sound]
'GmmDirectSum.gmm_modes_4d_k10_400' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparator replay

The command `lake comparator --paranoid` exited successfully and all six
kernels accepted the solution. NanoDa ran twice. These are local results and
carry no registry verdict.

```text
nanoda kernel accepts the solution
Lean paranoid kernel accepts the solution
checked 40599 declarations
lean4lean kernel accepts the solution
nanoda kernel accepts the solution
con-leche: accepted 40602 declarations (--verified)
con-leche kernel accepts the solution
con-ron: accepted 40602 declarations (--verified)
con-ron kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

## SHA-256 of the verified inputs

All 43 Lean files (the statement file, the solution entry and the 41 proof
modules), the Lake configuration, dependency manifest, toolchain and
Comparator configuration.

```text
e528af9027b129bd6ba489c851fca52677023bc9c4c440be0cf675a01a41987e  Challenge.lean
dfc63eddebbfb8170d23a769a73a738cac1a4c6b4d504caf78855f662863dc72  Lemmas/BasicGeometry.lean
73f9b157caae67b9306bc4333f9d02b3f15092c8ea28350300a1a55f223c87ec  Lemmas/Certify2D.lean
78774fd328d9371bfd2edadb4972f9155d320247abbce71a0cda2b334d9ffb0a  Lemmas/Defs.lean
ce92922cab9daf0f0d0d69bc085249138365e8046bbeda57dc01537d321621ee  Lemmas/DimLift.lean
241a52885849166a4c1dc4f8ca3bda946f4c5e2b2fdc2ee10fa270f6387441e7  Lemmas/DirectSum.lean
ef02bf645a2afc52b528c8b4916559128ee34a125843e00e37247d4445032273  Lemmas/DirectSumAux1.lean
a25f65abc00f12b0ad2da25eb3c117aaf54ac99689970b935d6a77ce8e7db312  Lemmas/DirectSumAux10.lean
414354a66c68073d0a919d781f0621f7b337bc46cb19767b3998cff7dcc06455  Lemmas/DirectSumAux11.lean
012e32689a9c021681cf999b32d8351dc095b24e7eeade7bbde6e77966aa33d2  Lemmas/DirectSumAux12.lean
a835a35d4e3fb942e22579e5ad1dd93703eef2526c967128e08f60480eeec9ec  Lemmas/DirectSumAux13.lean
90a554f8b09d3c2ee258e09afb606bd6c3b0ae2111aad7a265cd776bf16c869e  Lemmas/DirectSumAux14.lean
40590a7970fb42f59420cd10614a35e73f494f1c3d1c900dd8c31f4d99893d9d  Lemmas/DirectSumAux15.lean
0cfb6f9a4d743babdd83b5f54e878a47a471e6e5a10b7dbc8d504cf7f022167c  Lemmas/DirectSumAux16.lean
143c9d324cddd556b2a44be0fcf35de6a764caea575a03e3fd2b8112106fd755  Lemmas/DirectSumAux17.lean
463e1c81c7f135c5e2eadb6fa9afd2e06e79610826c49845bcdab339a5f47b30  Lemmas/DirectSumAux18.lean
09f661b5f88895bc7d4bc2634ffcfc26b059434dd3f97322411d32dbc211fbd3  Lemmas/DirectSumAux19.lean
274b7783642628d8c8a546aa97d717bc53fcee59d5387111b5f45f7802175e23  Lemmas/DirectSumAux2.lean
26b6600bfc8995031eb1aa75f9f771bfeb3dd3f637268987792b1d7a90bb9d2d  Lemmas/DirectSumAux3.lean
52a63c6ac67cbbe48538291258945a9bd85017137abb0fead97b3972d609c139  Lemmas/DirectSumAux4.lean
577d7d823a8a272b8402d5ee3fcba0794ac774cca4e74f54fd026407593986ed  Lemmas/DirectSumAux5.lean
0f7aa5410707738d2ea148a594e657546e2682a903fc599a3b0803935043fcd6  Lemmas/DirectSumAux6.lean
08934254aa10ad92c89b6763b859f5506d911ef8435c33dff96b2d729fef190a  Lemmas/DirectSumAux7.lean
17f258ba1d7b12ef72c877648233be7edadc37a4770d0b4404b891e75a5e1a29  Lemmas/DirectSumAux8.lean
34814708661b4de23fda8cf5ecd9dab6564662199d36132169383be806c49f93  Lemmas/DirectSumAux9.lean
151117cc809d5a616e0c3ed3193bba285b663d5ee62ec1acefbb99a1e9e7250d  Lemmas/ExpTaylor.lean
f11bbf94d742d2a8fa46c1edc5fc4a050a684bebff683ed3a5c0d90f3aac9b29  Lemmas/GmmRegularity.lean
afcd5f90754ff28ebb3d70d8a893ee38cc14eec3401e677aed10472b1448c062  Lemmas/RidgeEngine.lean
e60eb3a9d72f64bf588559cfdf337134fe77b3c56c4b8413fde51cecef6060df  Lemmas/Seed2Dk2.lean
879314c7936e93f61fc08f3c7b945594e0e27c51589de2f48fd5e0d351d50f6c  Lemmas/Seed2Dk3.lean
70da4cb56b220dab22b1a8bcf9dc5c36fb01ff8f691b8d612b3d14814a47d675  Lemmas/Seed2Dk3Core.lean
eb1b696cd06918b8e35ba7c75107b174e58c47452222ede50c0109ab180e2b2b  Lemmas/Seed2Dk3Far.lean
f71e9e943110787fc5a275ee7b5cea9b7b538e0fd809c0629fd40b715feda0cb  Lemmas/Seed2Dk5.lean
c0effcde2da4c79685bebf92868747a27c204d9db0d9aa6948340f181e2f9c3a  Lemmas/Seed2Dk5CentralConc.lean
c26f08ba9abc109fb0f0be1bbd8cedcf4ca673a5054618085c2f95d45970983b  Lemmas/Seed2Dk5CentralGrad.lean
390f1294d9d4d3660737f96580359171aaf9d22f2eb538ef8a8308550da0d8c7  Lemmas/Seed2Dk5Core.lean
7dc758222afdf03a5cc48958121d071830105d2d8f936e30f812e7a4dd1dcb73  Lemmas/Seed2Dk5Done.lean
63284791bd8902ef64e3a8c1b579e716bb05ffff4989f5fb559f168ab4d4f731  Lemmas/Seed2Dk5Far.lean
906b71471044b1a496e31ab2ed3c96fa3cee617e06b86f94539923b5393359c7  Lemmas/StrongConcavity.lean
c045fdf2826f173db1adca4e7e1340d9e031c08ffd205e77402714bdf71b0e5d  Lemmas/StrongConcavityConverse.lean
5b2f462e4a1af336c540256a539a1974d25c0d4a49bb8cc928411984f84f9780  Lemmas/StrongMax.lean
2acb4c6cd10d199fd9f4473d1efb6d20bc3a97d5e325c1aa9fc28e8b8c58d56e  Lemmas/ToAtLeastModes.lean
c65babbabaec7a17df533ff64cb002c42902f1923debf12a16bfc696e8d2d946  Main.lean
6b67617f9f4516858dc56938734ed5897e22da389484eda2a753a34aa5f4234d  lakefile.toml
6edf1f68b61ecfe7ca570a080329e96d9c304a9bf303f3345a0ebb6fe12e30bc  lake-manifest.json
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
2842521ded83011c066357fd69d422439bb54347f515e1f9c82e37ab762862df  comparator.json
```
