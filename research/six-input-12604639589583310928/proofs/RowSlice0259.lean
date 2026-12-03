import RowSlice0258

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group149_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState149)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group149_0 : verifiedNodes 0xffffffffcccccccc target 5 group149_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 92 [133, 1088, 1094], .cut 9 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound149 : excluded 0xffffffffcccccccc target 6 nodeState149 :=
  joinSelected (ps := (group149_0States ++ [])) (codes := (readCodes 19 0x69c1c78231c7863a2b087babbab087797a7a000000a7a9076bb6bb907)) (by decide) (by decide) (by decide +kernel) (verified_append group149_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState150 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x5500550044004400], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def group150_0States : List Position := (readCodes 1 0x164).map (stepNumber 0xffffffffcccccccc nodeState150)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group150_0 : verifiedNodes 0xffffffffcccccccc target 5 group150_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound150 : excluded 0xffffffffcccccccc target 6 nodeState150 :=
  joinSelected (ps := (group150_0States ++ [])) (codes := (readCodes 21 0x1c73cf0001c78234970870870c71c73c71c749c1c79361c7d261c79071c71e6)) (by decide) (by decide) (by decide +kernel) (verified_append group150_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState151 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x333333330000cccc, 0x5500550044004400], 2459565875921979528, 3689348813882969292, 6148914690950186052, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound151 : excluded 0xffffffffcccccccc target 6 nodeState151 :=
  joinSelected (ps := []) (codes := (readCodes 18 0x3cf8630870c78260871c7c7a1c73c71c7d261c79361c71e61c7907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group145_2States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_2 : verifiedNodes 0xffffffffcccccccc target 6 group145_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088], .cut 1 [3, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound145 : excluded 0xffffffffcccccccc target 7 nodeState145 :=
  joinSelected (ps := (group145_0States ++ ([nodeState146] ++ (group145_1States ++ ([nodeState147] ++ ([nodeState148] ++ ([nodeState149] ++ ([nodeState150] ++ ([nodeState151] ++ (group145_2States ++ [])))))))))) (codes := (readCodes 90 0x3cf8641c71c78230008238231c71c7864000863823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f087000087497823497087927087087823087497927497000000797a7a000a7a000000000000000000a7a000a7a907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group145_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState146] from ⟨nodeBound146, True.intro⟩) (verified_append group145_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState147] from ⟨nodeBound147, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState148] from ⟨nodeBound148, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState149] from ⟨nodeBound149, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState150] from ⟨nodeBound150, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState151] from ⟨nodeBound151, True.intro⟩) (verified_append group145_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group74_10States : List Position := (readCodes 1 0xc43).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_10 : verifiedNodes 0xffffffffcccccccc target 7 group74_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088]] (by decide +kernel)

def nodeState152 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 4557430887939886284, 1085102592520621068, 3689348813882969292, 1)

def group152_0States : List Position := (readCodes 7 0x750350650550850450050).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_0 : verifiedNodes 0xffffffffcccccccc target 6 group152_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 12 [133, 1088], .cut 0 [1061, 1027], .cut 24 [133, 1088, 1159], .cut 13 [133, 1088], .cut 24 [133, 1088, 3207], .cut 24 [133, 1088, 3207]] (by decide +kernel)

def nodeState153 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f3f3f3f00000000, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 4557430887737720832, 3435973836, 4557430887939886284, 3)

def group153_0States : List Position := (readCodes 3 0x354350050).map (stepNumber 0xffffffffcccccccc nodeState153)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group153_0 : verifiedNodes 0xffffffffcccccccc target 5 group153_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 115 [133, 1088, 3207], .cut 24 [133, 1088, 3206, 3240], .cut 12 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound153 : excluded 0xffffffffcccccccc target 6 nodeState153 :=
  joinSelected (ps := (group153_0States ++ [])) (codes := (readCodes 74 0x1c77a01c77a01e61c79071c70001c769c1c769cb8f9078239070a369c0870870c74970878070e60878230879231c73c71c71cf7974dc4dc79790790f907b0779782b82379708708f0872871c769c1c769c000a7aa7a0009074a3907d072dc2dc823c23087876087c667a7797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group153_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group152_1States : List Position := (readCodes 7 0x751351651551851451051).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_1 : verifiedNodes 0xffffffffcccccccc target 6 group152_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088], .cut 85 [133, 1088], .cut 2 [1060, 1027], .cut 48 [133, 1088, 1158], .cut 2 [1060], .cut 48 [133, 1088, 3206], .cut 48 [133, 1088, 3206]] (by decide +kernel)

def nodeState154 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f3f00000c0c0000, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 4557361348124344320, 281470681795788, 4557430887939886284, 3)

def group154_0States : List Position := (readCodes 1 0x354).map (stepNumber 0xffffffffcccccccc nodeState154)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group154_0 : verifiedNodes 0xffffffffcccccccc target 5 group154_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound154 : excluded 0xffffffffcccccccc target 6 nodeState154 :=
  joinSelected (ps := (group154_0States ++ [])) (codes := (readCodes 54 0x1c77a01c77a069c1c769c1c70001c769c1c769c78f823c232dc2dc69c0870870c7bab087c668760878230879231c73c71c71cf7974dc4dc7977974dc4dc79779782b82379708708f0872879074a3d07907)) (by decide) (by decide) (by decide +kernel) (verified_append group154_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group152_2States : List Position := (readCodes 3 0x652552452).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_2 : verifiedNodes 0xffffffffcccccccc target 6 group152_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088], .cut 55 [133, 1088], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState155 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f003f000c00cc00, 0x5555555544444444], 4539697693823388672, 71777214291247308, 4557430887939886284, 3)

def group155_0States : List Position := (readCodes 2 0x351051).map (stepNumber 0xffffffffcccccccc nodeState155)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group155_0 : verifiedNodes 0xffffffffcccccccc target 5 group155_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [131, 166, 1120], .cut 86 [133, 1088, 3206]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound155 : excluded 0xffffffffcccccccc target 6 nodeState155 :=
  joinSelected (ps := (group155_0States ++ [])) (codes := (readCodes 37 0x3cf1c73cf1c71c769c1c769c823a2ba2b8234980870870c708728f28f0874970870874971c73cf1c73cf4dc000a7aa7a000907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group155_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group152_3States : List Position := (readCodes 1 0x643).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_3 : verifiedNodes 0xffffffffcccccccc target 6 group152_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 116 [133, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
