import RowSlice0147

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0xffff000000000000,5), (0xff0000cccc0000,6), (0xcc008800cccc8888,6), (0xcccc0000,3), (0xffffaaaa88888888,8), (0xff00aa00cc008800,6), (0xcccc8888cccc8888,7), (0xaaaacccc8888,7), (0x55550000cccc0000,6), (0x7777222200000000,6), (0x5f5f00004c4c0000,6), (0xeeeeaaaa00000000,6), (0xfff0aaa0ccc0888,7), (0x55ff000044cc0000,6), (0xcfcf8a8a00000000,5), (0xfafa0000c8c80000,6), (0xcccc888888888888,6), (0xaa00aa00880088,4), (0xaaaa88888888,5), (0x4444000044440000,3), (0xff000000cc0000,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_ffff000000000000_5,⟨f_ff0000cccc0000_6,⟨f_cc008800cccc8888_6,⟨f_cccc0000_3,⟨f_ffffaaaa88888888_8,⟨f_ff00aa00cc008800_6,⟨f_cccc8888cccc8888_7,⟨f_aaaacccc8888_7,⟨f_55550000cccc0000_6,⟨f_7777222200000000_6,⟨f_5f5f00004c4c0000_6,⟨f_eeeeaaaa00000000_6,⟨f_fff0aaa0ccc0888_7,⟨f_55ff000044cc0000_6,⟨f_cfcf8a8a00000000_5,⟨f_fafa0000c8c80000_6,⟨f_cccc888888888888_6,⟨f_aa00aa00880088_4,⟨f_aaaa88888888_5,⟨f_4444000044440000_3,⟨f_ff000000cc0000_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffaaaacccc8888 target 0xaeeca8a888c00000 (points 0x51130202440c8888) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 9 0xc30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 3 [], .cut 1 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0xf0f0a0acccc8888, 0x3333222200000000, 0x5555000044440000], 1085097076721485960, 3435956360, 1085097073487644680, 1)

def group1_0States : List Position := (readCodes 4 0xb40740b30630).map (stepNumber 0xffffaaaacccc8888 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 4 [], .cut 5 [3141], .cut 4 []] (by decide +kernel)

def nodeState2 : Position := ([0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0xf0f0a0acccc8888, 0x33332222cccc8888, 0x5555000044440000], 3689330052606757000, 3435956360, 3689330049170800640, 1)

def group2_0States : List Position := (readCodes 9 0x550b40840b30830720520710510).map (stepNumber 0xffffaaaacccc8888 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1092, 1093], .cut 0 [1092, 1093], .cut 0 [1092, 1093], .cut 0 [1092, 1093], .cut 0 [1092, 1093], .cut 4 [], .cut 0 [1092, 1093], .cut 4 [], .cut 0 [1092, 1093]] (by decide +kernel)

def nodeState3 : Position := ([0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0xf0f0a0acccc8888, 0x33332222cccc8888, 0x5555000044440000, 0x5555aaaa44448888], 6149008514510784648, 187647121197192, 6148820867389587456, 1)

def nodeState4 : Position := ([0xff00aa00cc0088, 0x5050a0a44448888, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000], 361706384284485768, 1085097076721485960, 6149008514510784648, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffaaaacccc8888 target 4 nodeState4 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1d74a41d7fa01d7d171d71d80e4d17d174e44970d8497d17d177977973d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 3 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffaaaacccc8888 target 5 nodeState3 :=
  joinSelected (ps := ([nodeState4] ++ [])) (codes := (readCodes 54 0x69c1d80e41d84e41d74a41d70e41d8d17d170001d7d171d71e60e4d17d17d370d84974971d84d81d70d70d70e44974971e40e61d87977973d81d73d71d74dc0e47977972e4d177977973e64974dc497697)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 4 [nodeState4] from ⟨nodeBound4, True.intro⟩) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro))

def group2_1States : List Position := (readCodes 8 0xb43843b42842b32732621421).map (stepNumber 0xffffaaaacccc8888 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffaaaacccc8888 target 5 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1092, 1093], .cut 6 [1092, 1093], .cut 5 [2117, 1094], .cut 1 [], .cut 4 [], .cut 4 [], .cut 7 [], .cut 5 [3106, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffaaaacccc8888 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ ([nodeState3] ++ (group2_1States ++ [])))) (codes := (readCodes 162 0xe469c69c4b3fc04b34b369c69c0e4fc00e41e669c69cd17d36d17d1769cd171e6d36d180000e40e4d17d37d17d170e4d17000d37d374d869c4984977a049749769c4974d87a04d70000e40e4497d374974970e4497000d371e40000000e64dcd3649c79769c797797d367974dc69c798fb70e40e47972ec7977970e4797fb72ec2e4fb7d17d177973ee797797d17797fb73ee3e67974974974dc0004dc4dc4974977970006970000001d70000e40e41d84b31d81d80e41d80004b34e40001e61e61d8d17d171d81e61d8000d17d171d80000d82dc4974972dc0002dc1d84974972dc0000dc1d87977971d80001d82dc797797)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_1 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))))

def group1_1States : List Position := (readCodes 15 0x561b41741341641541841441041731531721521950550).map (stepNumber 0xffffaaaacccc8888 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 7 [1060], .cut 0 [1092], .cut 0 [1092], .cut 0 [1092], .cut 0 [1092], .cut 0 [], .cut 0 [], .cut 0 [1092], .cut 0 [1092], .cut 0 [], .cut 8 [], .cut 0 [1092], .cut 4 [], .cut 0 [1092]] (by decide +kernel)

def nodeState5 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0xf0f0a0acccc8888, 0x3333222200000000, 0x5555000044440000, 0x5555aaaa44448888], 6149008514510784648, 187647121197192, 6148820867389587456, 1)

def nodeState6 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0x5050a0a44448888, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000], 361706384284485768, 1085097076721485960, 6149008514510784648, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffaaaacccc8888 target 5 nodeState6 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x8641d7d261d71d769c1d71d81d88748641d84970d84971d81d87977973d81d80e41d84e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro)

def group5_0States : List Position := (readCodes 1 0x263).map (stepNumber 0xffffaaaacccc8888 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffaaaacccc8888 target 6 nodeState5 :=
  joinSelected (ps := ([nodeState6] ++ (group5_0States ++ []))) (codes := (readCodes 58 0x69c8741d88641d88641d7d261d71d80001d80001d7d261d7d26864d37864d370d84974971d84d81d70d70d7497d378644978661d87977973d81d73d71d74dc79786c864797fb7797797fb74974dc4976971d80e41d84e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro)))

def group1_2States : List Position := (readCodes 18 0xb64a64964864b54a54954854a53953b43743742642542442632432).map (stepNumber 0xffffaaaacccc8888 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffaaaacccc8888 target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1092], .cut 6 [1092], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 5 [2117], .cut 1 [], .cut 7 [1060], .cut 7 [1060], .cut 5 [34], .cut 7 [1060], .cut 7 [1060], .cut 5 [3106], .cut 5 [2], .cut 9 [], .cut 9 [], .cut 5 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffaaaacccc8888 target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState5] ++ (group1_2States ++ [])))))) (codes := (readCodes 186 0x864d36864c3369c69cc33d36c3386469c69c00069c69c000d36d3600069c69c000d36d36000864864000d37d37000864864000d37d374d869c4984977a049749769c4974d87a04d7497864497000d37d37000864864497d374970000008664dcd3649c79769c797797d367974dc69c798797864797c7aa6c86cc7a864864797a6c797fb7000fb7797000797797000797fb7000fb77974974974dc0004dc4dc4974977970006970000001d71d88641d8a7ac33c33a7a8648641d8c331d80000000001d80001d81d80001d80000000001d80000d82dc4974972dc0002dc1d84974972dc0000dc1d87977971d80001d82dc7977970e469c69c4b3d364b34b369c69c0e4d360e40000000000000001e80004974970e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group1_2 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))))

def group0_1States : List Position := (readCodes 1 0xe30).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 []] (by decide +kernel)

def nodeState7 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a00000000, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000], 1085097073285529600, 3435956360, 1085097073487644680, 3)

def group7_0States : List Position := (readCodes 15 0x561741541731631531431721521a60960950550930530).map (stepNumber 0xffffaaaacccc8888 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [1093], .cut 4 [], .cut 1 [], .cut 7 [3108], .cut 9 [3140], .cut 5 [3141], .cut 0 [3140], .cut 0 [3140], .cut 0 [], .cut 0 [3140], .cut 0 [], .cut 0 [3140], .cut 0 [3140], .cut 0 [3140], .cut 0 [3140]] (by decide +kernel)

end Rowsffffaaaacccc8888h9

end SixInput128114
