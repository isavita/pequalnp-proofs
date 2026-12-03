import RowSlice0257

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group142_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group142_0 : verifiedNodes 0xffffffffcccccccc target 5 group142_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound142 : excluded 0xffffffffcccccccc target 6 nodeState142 :=
  joinSelected (ps := (group142_0States ++ [])) (codes := (readCodes 25 0xa2c69c82369c0001c71c73cf8630870c78260871c71cf1c77971c7d261c79361c71e61c7907)) (by decide) (by decide) (by decide +kernel) (verified_append group142_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState143 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x11331133000044cc, 0x333333330000cccc, 0x5555555544444444], 1239353233198040268, 3689348813882969292, 6196766167144350924, 0)

def group143_0States : List Position := (readCodes 3 0x142241141).map (stepNumber 0xffffffffcccccccc nodeState143)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group143_0 : verifiedNodes 0xffffffffcccccccc target 5 group143_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060, 166, 1120], .cut 109 [2052, 1093], .cut 90 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound143 : excluded 0xffffffffcccccccc target 6 nodeState143 :=
  joinSelected (ps := (group143_0States ++ [])) (codes := (readCodes 21 0x1c73cf1c769c823497087087497797c7a000797a7a000000a7a3ee9079073ee)) (by decide) (by decide) (by decide +kernel) (verified_append group143_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group139_2States : List Position := (readCodes 2 0x664564).map (stepNumber 0xffffffffcccccccc nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_2 : verifiedNodes 0xffffffffcccccccc target 6 group139_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [133, 1088], .cut 107 [133, 1088]] (by decide +kernel)

def nodeState144 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x44cc44cc44cc0000, 0x5555555544444444], 4957412933946310656, 3689348813882969292, 6196766167144350924, 3)

def group144_0States : List Position := (readCodes 3 0x165251151).map (stepNumber 0xffffffffcccccccc nodeState144)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group144_0 : verifiedNodes 0xffffffffcccccccc target 5 group144_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 110 [133, 1088, 1094], .cut 111 [133, 1088], .cut 8 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound144 : excluded 0xffffffffcccccccc target 6 nodeState144 :=
  joinSelected (ps := (group144_0States ++ [])) (codes := (readCodes 21 0x69c1c70001c78230874974970874dc797797c7aa7a000000a7a9074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group144_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group139_3States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_3 : verifiedNodes 0xffffffffcccccccc target 6 group139_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2051, 166, 1120], .cut 56 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound139 : excluded 0xffffffffcccccccc target 7 nodeState139 :=
  joinSelected (ps := (group139_0States ++ ([nodeState140] ++ (group139_1States ++ ([nodeState141] ++ ([nodeState142] ++ ([nodeState143] ++ (group139_2States ++ ([nodeState144] ++ (group139_3States ++ [])))))))))) (codes := (readCodes 96 0x3cfa6c000a6c823000823823000823a6c000a6c8641c71c78230008238231c71c7864000863a6e000a6e087000087087000087a6e000a6e4d80004980871c70870870000874d81c70c74978234970879270870878230874979274970000004dc0001c71c7797000797a7a000a7a000000000000000000a7a000a7a3ee0003ee9070009079070009073ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group139_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState140] from ⟨nodeBound140, True.intro⟩) (verified_append group139_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState141] from ⟨nodeBound141, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState142] from ⟨nodeBound142, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState143] from ⟨nodeBound143, True.intro⟩) (verified_append group139_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState144] from ⟨nodeBound144, True.intro⟩) (verified_append group139_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group74_9States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_9 : verifiedNodes 0xffffffffcccccccc target 7 group74_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133, 1088]] (by decide +kernel)

def nodeState145 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group145_0States : List Position := (readCodes 19 0x563753653553453952552751a51651251951551151451750650550450).map (stepNumber 0xffffffffcccccccc nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_0 : verifiedNodes 0xffffffffcccccccc target 6 group145_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [133, 1088], .cut 9 [133, 1088], .cut 112 [133, 1088], .cut 9 [133, 1088], .cut 3 [4, 166, 1120], .cut 34 [133, 1088], .cut 34 [133, 1088], .cut 97 [133, 1088], .cut 3 [2052, 166, 1120], .cut 3 [2052, 166, 1120], .cut 113 [3075], .cut 34 [133, 1088], .cut 1 [133, 1088, 1093], .cut 106 [133, 1088], .cut 26 [133, 1088], .cut 58 [133, 1088], .cut 26 [133, 1088], .cut 55 [133, 1088], .cut 27 [133, 1088, 1093]] (by decide +kernel)

def nodeState146 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group146_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState146)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group146_0 : verifiedNodes 0xffffffffcccccccc target 5 group146_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound146 : excluded 0xffffffffcccccccc target 6 nodeState146 :=
  joinSelected (ps := (group146_0States ++ [])) (codes := (readCodes 25 0x1c73cf0001c782369ca2b69c1c79271c78230871c73c71c749c1c79361c7d261c79071c71e6)) (by decide) (by decide) (by decide +kernel) (verified_append group146_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group145_1States : List Position := (readCodes 1 0x454).map (stepNumber 0xffffffffcccccccc nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_1 : verifiedNodes 0xffffffffcccccccc target 6 group145_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [133, 1088]] (by decide +kernel)

def nodeState147 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x773377334400cccc], 8589339976393608396, 3689348813882969292, 6124988952853103616, 1)

def group147_0States : List Position := (readCodes 3 0x65361061).map (stepNumber 0xffffffffcccccccc nodeState147)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group147_0 : verifiedNodes 0xffffffffcccccccc target 5 group147_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088], .cut 114 [133, 1088, 3142], .cut 8 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound147 : excluded 0xffffffffcccccccc target 6 nodeState147 :=
  joinSelected (ps := (group147_0States ++ [])) (codes := (readCodes 25 0x69c1c71c70008231c7a2b1c7a6b4970870874974dcc7a797797000a7aa7a0004b39079074b3)) (by decide) (by decide) (by decide +kernel) (verified_append group147_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState148 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x22332233000088cc, 0x333333330000cccc, 0x5555555544444444], 2464351023540504780, 3689348813882969292, 6124988952853103616, 2)

def group148_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState148)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group148_0 : verifiedNodes 0xffffffffcccccccc target 5 group148_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [133, 1088, 3141, 2049], .cut 1 [3108, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound148 : excluded 0xffffffffcccccccc target 6 nodeState148 :=
  joinSelected (ps := (group148_0States ++ [])) (codes := (readCodes 25 0x1c769c1c769c1c769c1c73cf82328f08708728f797c7ac7a797000a7aa7a000b0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group148_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState149 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4400440044000000, 0x5555555544444444], 4899991162510639104, 3689348813882969292, 6124988952853103616, 3)

end Rowsffffffffcccccccch11

end SixInput128114
