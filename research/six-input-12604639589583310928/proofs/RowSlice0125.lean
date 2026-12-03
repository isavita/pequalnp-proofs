import RowSlice0124

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cccc4444h9

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0x4444cccc4444,7), (0xffff5555cc004400,8), (0xcc004400cccc4444,7), (0xffff000000000000,5), (0xcccc0000,3), (0xc0c44440c0c4444,6), (0xff000000cccc0000,6), (0xcccc4400cccc4400,7), (0x8888444488884444,6), (0x4c4c44444c4c4444,7), (0xff0000cccc0000,6), (0xffff555544444444,8), (0xfafa0000c8c80000,6), (0x445500004444,5), (0xcc004400cc004400,5), (0xcc884400cc884400,6), (0xf0ff5055c0cc4044,7), (0x4444444444444444,5), (0x5500550044004400,5), (0xff000000cc0000,4), (0xf0005500c0004400,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_4444cccc4444_7,⟨f_ffff5555cc004400_8,⟨f_cc004400cccc4444_7,⟨f_ffff000000000000_5,⟨f_cccc0000_3,⟨f_c0c44440c0c4444_6,⟨f_ff000000cccc0000_6,⟨f_cccc4400cccc4400_7,⟨f_8888444488884444_6,⟨f_4c4c44444c4c4444_7,⟨f_ff0000cccc0000_6,⟨f_ffff555544444444_8,⟨f_fafa0000c8c80000_6,⟨f_445500004444_5,⟨f_cc004400cc004400_5,⟨f_cc884400cc884400_6,⟨f_f0ff5055c0cc4044_7,⟨f_4444444444444444_5,⟨f_5500550044004400_5,⟨f_ff000000cc0000_4,⟨f_f0005500c0004400_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffff5555cccc4444 target 0xaeec044488c04040 (points 0x51135111440c0404) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 11 0xc30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xffff5555cccc4444 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffff5555cccc4444 target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 4 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0xf0f0505cccc4444, 0x3333111100000000, 0x5555555544444444], 1085091557688493124, 3435938884, 1085091554454668292, 1)

def group1_0States : List Position := (readCodes 4 0xb40740b30630).map (stepNumber 0xffff5555cccc4444 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffff5555cccc4444 target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 5 [], .cut 2 [3141], .cut 5 []] (by decide +kernel)

def nodeState2 : Position := ([0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0xf0f0505cccc4444, 0x33331111cccc4444, 0x5555555544444444], 3689311287894623300, 3435938884, 3689311284458684416, 1)

def nodeState3 : Position := ([0xff005500cc0044, 0xff555500cc4444, 0xf0f05050c0c0404, 0xf0f0505cccc4444, 0x33331111cccc4444, 0x5555555544444444], 71869942635185220, 93823560598596, 71776484146806852, 1)

def group3_0States : List Position := (readCodes 2 0x31221).map (stepNumber 0xffff5555cccc4444 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffff5555cccc4444 target 4 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3108], .cut 7 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffff5555cccc4444 target 5 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 54 0x69c0a369c4e369c907907918b8f9079079270980870874c70a3087087927bab29c78f78f69c0a378f78f6ab90778f90700008700008768f93669cba769c0a30ab0a32a3907b0790790f08708f087287787)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro))

def group2_0States : List Position := (readCodes 15 0xb43843b42842b32732b50750b40840b30830a20920a10).map (stepNumber 0xffff5555cccc4444 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffff5555cccc4444 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1060], .cut 6 [3108], .cut 0 [1092, 1093], .cut 0 [1092, 1093], .cut 1 [1060], .cut 0 [1092, 1093], .cut 1 [1060], .cut 0 [1092, 1093], .cut 9 [1060], .cut 2 [2117, 1094], .cut 4 [], .cut 5 [], .cut 5 [], .cut 8 [], .cut 2 [3106, 1094]] (by decide +kernel)

def nodeState4 : Position := ([0x555500004444, 0xff005500cc0044, 0x505050544444444, 0xf0f05050c0c0404, 0x33331111cccc4444, 0x5555555544444444], 361700865251492932, 1085091557688493124, 6148914690950186052, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffff5555cccc4444 target 5 nodeState4 :=
  joinSelected (ps := []) (codes := (readCodes 21 0xd180a3d18fa069cb8f9079079270874d8087907907b0790790f907d07907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro)

def group2_1States : List Position := (readCodes 1 0xb53).map (stepNumber 0xffff5555cccc4444 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffff5555cccc4444 target 5 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffff5555cccc4444 target 6 nodeState2 :=
  joinSelected (ps := ([nodeState3] ++ (group2_0States ++ ([nodeState4] ++ (group2_1States ++ []))))) (codes := (readCodes 162 0x4f469c69c0a3fc00a30a369c69c4f4fc04f300069c69c907d3690790769c907000d36d180000a3b8f9079279079070a39070009279274d869c4980877a008708769c0874d87a04d70000a30a30879270870870a3087000927927000000bab4dcd3649c79769c797797d367974dc69c798ba70a30a37972ab7977970a3797ba72ab2a3ba7907907797b0fb07797907907ba7b0f90f7970870874dc28f08f4dc08708779728f28700000029c0000a30a378f4b378f78f0a378f0004b34a300090790778fd17d0778f907907000d1791778f08708700049709700008708778f49748778fba7787000797787000ba7ba778f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group2_1 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro)))))

def group1_1States : List Position := (readCodes 2 0x950550).map (stepNumber 0xffff5555cccc4444 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffff5555cccc4444 target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 8 [1060]] (by decide +kernel)

def nodeState5 : Position := ([0xcccc4444, 0xff005500cc0044, 0xff555500cc4444, 0xf0f05050c0c0404, 0xf0f0505cccc4444, 0x3333111100000000, 0x5555555544444444], 71869942635185220, 93823560598596, 71776484146806852, 1)

def group5_0States : List Position := (readCodes 5 0x342042232241141).map (stepNumber 0xffff5555cccc4444 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffff5555cccc4444 target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1122, 1093], .cut 2 [2115, 1157], .cut 6 [3108], .cut 7 [], .cut 1 [2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffff5555cccc4444 target 6 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 58 0x83469c82369c69c93669c9368239278239270980870874c7087927823087bab29c78f78f69c78fa3b82378f00078f78f00008700008768f93669cba769c82382b823a23ba7000000ba708708f08728778778f0a378f6ab)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 25 0x954854a53953b43743742642542442b61761a51951b41741341641541841441041a31931a21).map (stepNumber 0xffff5555cccc4444 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffff5555cccc4444 target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1060], .cut 6 [3108], .cut 0 [1092], .cut 0 [], .cut 0 [], .cut 0 [1092], .cut 1 [], .cut 1 [1060], .cut 1 [], .cut 1 [], .cut 1 [1060], .cut 8 [1060], .cut 8 [1060], .cut 0 [1092], .cut 9 [1060], .cut 2 [67], .cut 3 [1060], .cut 2 [2115], .cut 11 [], .cut 2 [2117], .cut 4 [], .cut 8 [1060], .cut 8 [1060], .cut 2 [34], .cut 8 [1060]] (by decide +kernel)

def group1_3States : List Position := (readCodes 2 0xb54a54).map (stepNumber 0xffff5555cccc4444 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffff5555cccc4444 target 6 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1060], .cut 2 [3106]] (by decide +kernel)

def nodeState6 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0x505050544444444, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444], 361700865251492932, 1085091557688493124, 6148914690950186052, 0)

def group6_0States : List Position := (readCodes 2 0x331031).map (stepNumber 0xffff5555cccc4444 nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffff5555cccc4444 target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffff5555cccc4444 target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 25 0xc74823823c7469c8239278239270874d80874d84dc7977974dc00078f78f000b8fb8f0a34f4)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group1_4States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xffff5555cccc4444 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_4 : verifiedNodes 0xffff5555cccc4444 target 6 group1_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1026], .cut 12 [2050], .cut 10 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffff5555cccc4444 target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState5] ++ (group1_2States ++ (group1_3States ++ ([nodeState6] ++ (group1_4States ++ []))))))))) (codes := (readCodes 186 0xc74d36c3482369c69c823d36823c7469c69c00069c69c000d36d3600069c69c000d36d360008238230009279270008238230009279274d869c4980877a008708769c0874d87a04d7087823087000927927000823823087927087000000bab4dcd3649c79769c797797d367974dc69c798797823797c7aa2b82bc7a823823797a2b797ba7000ba7797000797797000797ba7000ba77970870874dc28f08f4dc08708779728f28700000029c78f82378f000c3383300082382378fc3378f00000000078f00078f78f00078f00000000078f08708700049709700008708778f49748778fba7787000797787000ba7ba778f79778f4f469c69c0a3d360a30a369c69c4f4d364f3000000000000000b8f0000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group1_2 (verified_append group1_3 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group1_4 (show verifiedNodes 0xffff5555cccc4444 target 6 [] from True.intro)))))))))

end Rowsffff5555cccc4444h9

end SixInput128114
