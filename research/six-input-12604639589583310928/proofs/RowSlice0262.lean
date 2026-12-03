import RowSlice0261

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_0 : verifiedNodes 0xffffffffcccccccc target 5 group170_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound170 : excluded 0xffffffffcccccccc target 6 nodeState170 :=
  joinSelected (ps := (group170_0States ++ [])) (codes := (readCodes 27 0x1c74971c74d71c769c1c769c8270c708708769c0009234974dc497697bab497bab497497907907bab)) (by decide) (by decide) (by decide +kernel) (verified_append group170_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group165_3States : List Position := (readCodes 5 0xa64964864b54754).map (stepNumber 0xffffffffcccccccc nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_3 : verifiedNodes 0xffffffffcccccccc target 6 group165_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088], .cut 6 [34, 166, 1120], .cut 119 [133, 1088], .cut 27 [133, 1088], .cut 27 [133, 1088]] (by decide +kernel)

def nodeState171 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4545454544440404, 0x5555555544444444], 4991471925810430980, 3472328295419265216, 6148914690950186052, 3)

def group171_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState171)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group171_0 : verifiedNodes 0xffffffffcccccccc target 5 group171_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [133, 1088, 1094], .cut 33 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound171 : excluded 0xffffffffcccccccc target 6 nodeState171 :=
  joinSelected (ps := (group171_0States ++ [])) (codes := (readCodes 25 0x69c1c78231c78648648238238640870874974d84dc7977974dca7a000000a7a9074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group171_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound165 : excluded 0xffffffffcccccccc target 7 nodeState165 :=
  joinSelected (ps := (group165_0States ++ ([nodeState166] ++ ([nodeState167] ++ ([nodeState168] ++ (group165_1States ++ ([nodeState169] ++ (group165_2States ++ ([nodeState170] ++ (group165_3States ++ ([nodeState171] ++ []))))))))))) (codes := (readCodes 78 0x8641c71c782369c69c8231c71c786469c69c0001c71c700069c69c0001c71c700069c69c0000009274d869c4984971c71c749769c4974d81c71c7000000087797000797000000000000000000797000797a7a000a7a000000000000000000a7a000a7a4b30004b39070009079070009074b30004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group165_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState166] from ⟨nodeBound166, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState167] from ⟨nodeBound167, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState168] from ⟨nodeBound168, True.intro⟩) (verified_append group165_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState169] from ⟨nodeBound169, True.intro⟩) (verified_append group165_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState170] from ⟨nodeBound170, True.intro⟩) (verified_append group165_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState171] from ⟨nodeBound171, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))))

def group74_11States : List Position := (readCodes 3 0xe53d53c53).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_11 : verifiedNodes 0xffffffffcccccccc target 7 group74_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1088], .cut 27 [133, 1088], .cut 47 [1060]] (by decide +kernel)

def nodeState172 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group172_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffcccccccc nodeState172)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group172_0 : verifiedNodes 0xffffffffcccccccc target 6 group172_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [133, 1088], .cut 120 [133, 1088]] (by decide +kernel)

def nodeState173 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group173_0States : List Position := (readCodes 4 0x350150320120).map (stepNumber 0xffffffffcccccccc nodeState173)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group173_0 : verifiedNodes 0xffffffffcccccccc target 5 group173_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1157, 166, 1120], .cut 33 [3205, 166, 1120], .cut 34 [1061], .cut 33 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound173 : excluded 0xffffffffcccccccc target 6 nodeState173 :=
  joinSelected (ps := (group173_0States ++ [])) (codes := (readCodes 65 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879792669c92669c78f78f823c238664d88664d8ba7797ba779769c90790792669c9261c71c70008230008230870874d88664dc7974dc797000a7a000a7a1e6)) (by decide) (by decide) (by decide +kernel) (verified_append group173_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group172_1States : List Position := (readCodes 4 0x551151451750).map (stepNumber 0xffffffffcccccccc nodeState172)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group172_1 : verifiedNodes 0xffffffffcccccccc target 6 group172_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [133, 1088], .cut 6 [4, 166, 1120], .cut 34 [133, 1088], .cut 34 [133, 1088]] (by decide +kernel)

def nodeState174 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5050ffff4040cccc, 0x5555555544444444], 5787406992930819276, 281470681795788, 5787213826776645696, 1)

def group174_0States : List Position := (readCodes 2 0x165354).map (stepNumber 0xffffffffcccccccc nodeState174)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group174_0 : verifiedNodes 0xffffffffcccccccc target 5 group174_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2052, 166, 1120], .cut 1 [133, 1088, 3140, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound174 : excluded 0xffffffffcccccccc target 6 nodeState174 :=
  joinSelected (ps := (group174_0States ++ [])) (codes := (readCodes 54 0xa3a69c00069c1c700082478f78f69c1d878f78fc2382378f78f82349869c4d84d88668664d80874d878f82378f49c7977974dc4dc7977974dc4dc7977974dc78778782378f7974dc4d87974b39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group174_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group172_2States : List Position := (readCodes 11 0x454953553752652552452751a51651251).map (stepNumber 0xffffffffcccccccc nodeState172)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group172_2 : verifiedNodes 0xffffffffcccccccc target 6 group172_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2052, 166, 1120], .cut 6 [2052, 166, 1120], .cut 113 [3074], .cut 34 [133, 1088], .cut 8 [133, 1088], .cut 77 [133, 1088], .cut 8 [133, 1088], .cut 55 [133, 1088], .cut 1 [133, 1088, 1092], .cut 27 [133, 1088], .cut 119 [133, 1088]] (by decide +kernel)

def nodeState175 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x737373734040cccc], 8319119875519859916, 3689348813882969292, 5787213826776645696, 1)

def group175_0States : List Position := (readCodes 2 0x361061).map (stepNumber 0xffffffffcccccccc nodeState175)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group175_0 : verifiedNodes 0xffffffffcccccccc target 5 group175_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 117 [133, 1088, 3142]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound175 : excluded 0xffffffffcccccccc target 6 nodeState175 :=
  joinSelected (ps := (group175_0States ++ [])) (codes := (readCodes 25 0x69c1c71c769c8231c769c1c769c4d80870874974dc7977974dc000a7aa7a0004b39079074b3)) (by decide) (by decide) (by decide +kernel) (verified_append group175_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState176 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2323232300008c8c, 0x333333330000cccc, 0x5555555544444444], 2531906048743214220, 3689348813882969292, 5787213826776645696, 2)

def group176_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group176_0 : verifiedNodes 0xffffffffcccccccc target 5 group176_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [133, 1088, 3140, 2049], .cut 48 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound176 : excluded 0xffffffffcccccccc target 6 nodeState176 :=
  joinSelected (ps := (group176_0States ++ [])) (codes := (readCodes 25 0x92869c92769ce3a69c1c71c7823087087866497797c7ac7a797000a7aa7a0009071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group176_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
