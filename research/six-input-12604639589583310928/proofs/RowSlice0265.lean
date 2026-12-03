import RowSlice0264

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound192 : excluded 0xffffffffcccccccc target 6 nodeState192 :=
  joinSelected (ps := ([nodeState193] ++ [])) (codes := (readCodes 18 0x69c0000874974970874dc7977974dc823c2378f78f907d17b8f907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState193] from ⟨nodeBound193, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound188 : excluded 0xffffffffcccccccc target 7 nodeState188 :=
  joinSelected (ps := (group188_0States ++ ([nodeState189] ++ (group188_1States ++ ([nodeState190] ++ ([nodeState192] ++ [])))))) (codes := (readCodes 57 0x8240000001c7000000864087000087866000866866000866087000087797000797c7a000c7ac7a000c7a797000797000000000a7a000a7aa7a000a7a0000000009070009071e60001e61e60001e6907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group188_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState189] from ⟨nodeBound189, True.intro⟩) (verified_append group188_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState190] from ⟨nodeBound190, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState192] from ⟨nodeBound192, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState194 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4444444444440000, 0x5555555544444444], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def group194_0States : List Position := (readCodes 7 0x551151451750650550450).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_0 : verifiedNodes 0xffffffffcccccccc target 6 group194_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1088], .cut 64 [133, 1088, 1095], .cut 34 [133, 1088], .cut 64 [133, 1088, 3143], .cut 2 [1060], .cut 48 [133, 1088, 1094], .cut 48 [133, 1088, 1094]] (by decide +kernel)

def nodeState195 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4444444444440000, 0x4444ffff4444cccc, 0x5555555544444444], 4919338164822527180, 281470681795788, 4919131752989196288, 1)

def group195_0States : List Position := (readCodes 1 0x354).map (stepNumber 0xffffffffcccccccc nodeState195)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group195_0 : verifiedNodes 0xffffffffcccccccc target 5 group195_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 111 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound195 : excluded 0xffffffffcccccccc target 6 nodeState195 :=
  joinSelected (ps := (group195_0States ++ [])) (codes := (readCodes 54 0x1c79361c7d26bb00008241c78641d81d8864c6478f4d80870870c74d80870874d80874974970874970870874971c73c71c71cf4dc7977974dc4dc7977974dc79786c86479708708f087287d079079074e4)) (by decide) (by decide) (by decide +kernel) (verified_append group195_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group194_1States : List Position := (readCodes 5 0x452751a51651251).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_1 : verifiedNodes 0xffffffffcccccccc target 6 group194_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 111 [133, 1088], .cut 111 [133, 1088], .cut 2 [1060, 3104], .cut 48 [133, 1088, 3142], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState196 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x44ff44ff44cc00cc, 0x5555555544444444], 4971768376801886412, 71777214291247308, 4919131752989196288, 1)

def group196_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState196)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group196_0 : verifiedNodes 0xffffffffcccccccc target 5 group196_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 93 [133, 1088, 1094], .cut 9 [131, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound196 : excluded 0xffffffffcccccccc target 6 nodeState196 :=
  joinSelected (ps := (group196_0States ++ [])) (codes := (readCodes 37 0x1c73cf1c73cf1c78231c7863a6c823823a2b4980870870c728f08708728f4970870874971c73cf1c73cf4dca7a000000a7ab0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group196_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group194_2States : List Position := (readCodes 1 0x652).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_2 : verifiedNodes 0xffffffffcccccccc target 6 group194_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

def nodeState197 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4400440044000000, 0x5555555544444444], 4899991162510639104, 71777214291247308, 4919131752989196288, 3)

def group197_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState197)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group197_0 : verifiedNodes 0xffffffffcccccccc target 5 group197_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 92 [133, 1088, 1094], .cut 9 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound197 : excluded 0xffffffffcccccccc target 6 nodeState197 :=
  joinSelected (ps := (group197_0States ++ [])) (codes := (readCodes 31 0x69c1c78231c7863a2b4980870870c7087babbab0874970870874971c73c71c71cf797a7a000000a7a9076bb6bb907)) (by decide) (by decide) (by decide +kernel) (verified_append group197_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group194_3States : List Position := (readCodes 1 0x453).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_3 : verifiedNodes 0xffffffffcccccccc target 6 group194_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1088]] (by decide +kernel)

def nodeState198 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4f4f4f4f4c4c0c0c, 0x5555555544444444], 5714873654157511692, 1085102592520621068, 4919131752989196288, 1)

def group198_0States : List Position := (readCodes 5 0x354352052351051).map (stepNumber 0xffffffffcccccccc nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_0 : verifiedNodes 0xffffffffcccccccc target 5 group198_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [68, 1093], .cut 34 [133, 1088, 3206], .cut 8 [133, 1088], .cut 55 [133, 1088], .cut 27 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound198 : excluded 0xffffffffcccccccc target 6 nodeState198 :=
  joinSelected (ps := (group198_0States ++ [])) (codes := (readCodes 29 0x69c1c769c1c71c769c1c769c00082382392769c1c74971c7087000797797000000a7aa7a0009074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group198_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group194_4States : List Position := (readCodes 1 0x653).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_4 : verifiedNodes 0xffffffffcccccccc target 6 group194_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1088]] (by decide +kernel)

def nodeState199 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4040404040400000, 0x5555555544444444], 4629771061636890624, 1085102592520621068, 4919131752989196288, 3)

def group199_0States : List Position := (readCodes 4 0x251151250150).map (stepNumber 0xffffffffcccccccc nodeState199)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group199_0 : verifiedNodes 0xffffffffcccccccc target 5 group199_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 118 [133, 1088, 3207], .cut 34 [133, 1088], .cut 117 [133, 1088, 1094], .cut 2 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound199 : excluded 0xffffffffcccccccc target 6 nodeState199 :=
  joinSelected (ps := (group199_0States ++ [])) (codes := (readCodes 23 0x7a01c769c1c769c9274980870870c74974dc7977974dca7a000000a7a907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group199_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group194_5States : List Position := (readCodes 4 0xb65765954554).map (stepNumber 0xffffffffcccccccc nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_5 : verifiedNodes 0xffffffffcccccccc target 6 group194_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 121 [133, 1088], .cut 121 [133, 1088], .cut 119 [133, 1088], .cut 5 [1]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound194 : excluded 0xffffffffcccccccc target 7 nodeState194 :=
  joinSelected (ps := (group194_0States ++ ([nodeState195] ++ (group194_1States ++ ([nodeState196] ++ (group194_2States ++ ([nodeState197] ++ (group194_3States ++ ([nodeState198] ++ (group194_4States ++ ([nodeState199] ++ (group194_5States ++ [])))))))))))) (codes := (readCodes 54 0x69c0000008230870000874970004974970004970870000874dc0004dc7970007977970007974dc0004dca7a000a7a000000000000000000a7a000a7a9070009074b30004b34b30004b3907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group194_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState195] from ⟨nodeBound195, True.intro⟩) (verified_append group194_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState196] from ⟨nodeBound196, True.intro⟩) (verified_append group194_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState197] from ⟨nodeBound197, True.intro⟩) (verified_append group194_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState198] from ⟨nodeBound198, True.intro⟩) (verified_append group194_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState199] from ⟨nodeBound199, True.intro⟩) (verified_append group194_5 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
