import RowSlice0092

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9

def floors : List (Nat × Nat) := [(0x4c4c00004c4c0000,5), (0x4c4c4c4c4c4c,7), (0x4c004c004c004c00,6), (0x444444444c4c4c4c,7), (0x4c4c44444c4c4444,7), (0x4848484848484848,6), (0x555500004444,5), (0x4444444444444444,5), (0x5f5f000000000000,4), (0x5555505044444040,6), (0x4c4c0000,3), (0x8084c4c08084c4c,6), (0x48484848,4), (0x4f4f4f4f00000000,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_4c4c00004c4c0000_5,⟨f_4c4c4c4c4c4c_7,⟨f_4c004c004c004c00_6,⟨f_444444444c4c4c4c_7,⟨f_4c4c44444c4c4444_7,⟨f_4848484848484848_6,⟨f_555500004444_5,⟨f_4444444444444444_5,⟨f_5f5f000000000000_4,⟨f_5555505044444040_6,⟨f_4c4c0000_3,⟨f_8084c4c08084c4c_6,⟨f_48484848_4,⟨f_4f4f4f4f00000000_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0x5f5f5f5f4c4c4c4c target 0x51135313440c0c0c (points 0xe4c0c4c08404040) = true := by decide +kernel
def nodeState0 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0xd30c30f20e20d20c20f10e10d10c10).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 []] (by decide +kernel)

def nodeState1 : Position := ([0x44444444, 0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 1145324612, 1280068684, 723401728347080712, 2)

def group1_0States : List Position := (readCodes 16 0xb50a50950850940540b30a30930830b20a20920820b10710).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3200], .cut 1 [4], .cut 4 [100], .cut 1 [3], .cut 1 [2051], .cut 4 [3172], .cut 2 [], .cut 2 [2051], .cut 2 [2051], .cut 2 [], .cut 3 [3200], .cut 1 [1028], .cut 5 [], .cut 1 [1060], .cut 1 [2084], .cut 5 []] (by decide +kernel)

def nodeState2 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131344444444], 1374463284748764228, 1145324612, 1374463283603439616, 1)

def group2_0States : List Position := (readCodes 14 0xb53853b43743732532731531a21921750550730530).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3200], .cut 3 [3200], .cut 1 [], .cut 1 [], .cut 2 [2051], .cut 2 [2051], .cut 6 [1027], .cut 4 [2052], .cut 2 [2051], .cut 2 [2051], .cut 7 [], .cut 5 [2052], .cut 1 [2052], .cut 1 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 171 0xbab823823087927087087823087bab927923000864863e3a823823e3a86469c00082369c000000bac4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f2877970007974dce3a4dc4dc0004dc797e3a7972dc8232dc78fc3378f78f82378f2dcc332dc78f0870872dc4970972dc08708778f49748778f00078f2dce3a2dc2dc0002dc78fe3a78f78fba7787000797787000ba7ba778f79778f0e4000b8f9078239079070009070e48238239070870870e4bab0e40e4087087907bab8079070009070e4e3a0e30e40000e4907e3a907b0f797b07907ba7907907797907b0fba790fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def group1_1States : List Position := (readCodes 5 0x851b41741960560).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2052], .cut 3 [3200], .cut 3 [3200], .cut 8 []] (by decide +kernel)

def nodeState3 : Position := ([0x44444444, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 1085102592318504960, 1280068684, 1085102592520621068, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState3 :=
  joinSelected (ps := []) (codes := (readCodes 55 0x879278230878239278230e4bab863823824823f9c0e4e3a0e30e379782b82379708708f0872877972e40e47977974dc4dc79778f83382378f08709708748778f4e40e478f78f2dc2dc78f787787ba778f0a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro)

def nodeState4 : Position := ([0x44444444, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 1374463284883508300, 1280068684, 1374463283603439616, 1)

def group4_0States : List Position := (readCodes 14 0xb53853b43743732532b51851731531a21921b50750).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3200], .cut 1 [4], .cut 2 [2051], .cut 2 [2051], .cut 6 [1027], .cut 4 [2052], .cut 8 [], .cut 1 [2052], .cut 2 [2051], .cut 2 [2051], .cut 7 [], .cut 5 [2052], .cut 3 [3200], .cut 1 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 114 0xbab823823087927087087823087bab9279230000e40e3e1c823e1ce1c0e4e1c000823823000000f1cba7823823797a2b797797823797ba7a2ba237970870874dc28f08f4dc08708779728f2877970007974dce1c4dc4dc0004dc797e1c79700082382378fc3378f78f82378f000c33c2378f0870872dc4970972dc08708778f49748778f00078f2dce1c2dc2dc0002dc78fe1c78f78fba7787000797787000ba7ba778f79778f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 14 0xa65965b64864b54754743543742542a32932961561).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2052], .cut 2 [2051], .cut 2 [2051], .cut 6 [], .cut 4 [2052], .cut 2 [2051], .cut 2 [2051], .cut 7 [], .cut 5 [2052], .cut 1 [2052], .cut 1 [2052], .cut 1 [2052], .cut 1 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState3] ++ ([nodeState4] ++ (group1_2States ++ []))))))) (codes := (readCodes 174 0x87823087000927827000823823087927087000864863e3a823823e3a864824000823823000000bac797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f2877970007974dce3a4dc4dc0004dc797e3a79778f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f49748778f00078f2dce3a2dc2dc0002dc78fe3a78f78fba7787000797787000ba7ba778f79778f0000000000000870870e4bab0e40e4087087000babbab0000000e3000000000000087087000babbab000087087000babbab00000069c0007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group1_2 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro)))))))

def group0_1States : List Position := (readCodes 1 0xf30).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 []] (by decide +kernel)

def nodeState5 : Position := ([0xc0c0c0c, 0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 202116108, 1280068684, 1085102592520621068, 0)

def group5_0States : List Position := (readCodes 16 0xb50750b40a40940840b30a30930830b20a20920820b10710).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2084], .cut 9 [], .cut 1 [2083], .cut 1 [35], .cut 9 [], .cut 2 [], .cut 2 [35], .cut 2 [35], .cut 2 [], .cut 1 [4], .cut 3 [36], .cut 5 [], .cut 1 [3076], .cut 10 [], .cut 1 [3108]] (by decide +kernel)

def nodeState6 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313130c0c0c0c], 1374463283805555724, 202116108, 1374463283603439616, 1)

def group6_0States : List Position := (readCodes 7 0x540a30930a20920b10810).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [35], .cut 1 [36], .cut 2 [35], .cut 2 [35], .cut 3 [36], .cut 8 [], .cut 10 []] (by decide +kernel)

def nodeState7 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x131313130c0c0c0c], 1085102593598573644, 1280068684, 1085102592520621068, 1)

def group7_0States : List Position := (readCodes 1 0x40).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [35]] (by decide +kernel)

def nodeState8 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x131313130c0c0c0c], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0x5f5f5f5f4c4c4c4c target 4 nodeState8 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x87087f1c924b8f69c907907b8f69c69cb8fb87b87797b8fb8f78f78f2dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 3 [] from True.intro)

end Rows5f5f5f5f4c4c4c4ch9

end SixInput128114
