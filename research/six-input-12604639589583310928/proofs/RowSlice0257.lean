import RowSlice0256

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group74_7States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_7 : verifiedNodes 0xffffffffcccccccc target 7 group74_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

def nodeState135 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x330033000000cc00, 0x333333330000cccc, 0x5555555544444444], 3674993371027393536, 71777214291247308, 3689348813882969292, 3)

def group135_0States : List Position := (readCodes 15 0x443942542b41741341641541841441041740640540440).map (stepNumber 0xffffffffcccccccc nodeState135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group135_0 : verifiedNodes 0xffffffffcccccccc target 6 group135_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088, 3077], .cut 1 [133, 1088], .cut 3 [2181, 166, 1120], .cut 1 [133, 1088], .cut 1 [133, 1088, 3077], .cut 1 [133, 1088, 3077], .cut 1 [133, 1088, 3077], .cut 1 [133, 1088], .cut 2 [100, 1093], .cut 1 [133, 1088], .cut 1 [133, 1088], .cut 1 [133, 1088, 3077], .cut 8 [133, 1088], .cut 90 [133, 1088], .cut 85 [133, 1088]] (by decide +kernel)

def nodeState136 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f0f3f0f0c0ccc0c, 0x5555555544444444], 4543919882899344396, 1085102592520621068, 3674993371027393536, 1)

def group136_0States : List Position := (readCodes 2 0x351051).map (stepNumber 0xffffffffcccccccc nodeState136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group136_0 : verifiedNodes 0xffffffffcccccccc target 5 group136_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088, 3077], .cut 1 [133, 1088, 3206]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound136 : excluded 0xffffffffcccccccc target 6 nodeState136 :=
  joinSelected (ps := (group136_0States ++ [])) (codes := (readCodes 33 0x3cf1c73cf1c71c769c1c769c92782382392769c1c728f1c708782328f28f9277974dc4dc797000a7aa7a000907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group136_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group135_1States : List Position := (readCodes 5 0x864b54754743643).map (stepNumber 0xffffffffcccccccc nodeState135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group135_1 : verifiedNodes 0xffffffffcccccccc target 6 group135_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088], .cut 90 [133, 1088], .cut 81 [133, 1088], .cut 3 [35, 166, 1120], .cut 90 [133, 1088]] (by decide +kernel)

def nodeState137 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x775577554444cc44], 8598910271635115076, 3674993371027393536, 6148914690950186052, 1)

def group137_0States : List Position := (readCodes 2 0x361061).map (stepNumber 0xffffffffcccccccc nodeState137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group137_0 : verifiedNodes 0xffffffffcccccccc target 5 group137_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088], .cut 1 [133, 1088, 3142]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound137 : excluded 0xffffffffcccccccc target 6 nodeState137 :=
  joinSelected (ps := (group137_0States ++ [])) (codes := (readCodes 25 0x1c78648238238643cf8233cf8644d80870874d84dc7977974dc000a7aa7a0001e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group137_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group135_2States : List Position := (readCodes 1 0xa64).map (stepNumber 0xffffffffcccccccc nodeState135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group135_2 : verifiedNodes 0xffffffffcccccccc target 6 group135_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 107 [133, 1088]] (by decide +kernel)

def nodeState138 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4455445544440044, 0x5555555544444444], 4923916900607721540, 3674993371027393536, 6148914690950186052, 3)

def group138_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group138_0 : verifiedNodes 0xffffffffcccccccc target 5 group138_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088, 1094], .cut 4 [2052, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound138 : excluded 0xffffffffcccccccc target 6 nodeState138 :=
  joinSelected (ps := (group138_0States ++ [])) (codes := (readCodes 25 0x1c73cf8233cf86486482382386428f08708728f4dc7977974dca7a000000a7ab0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group138_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound135 : excluded 0xffffffffcccccccc target 7 nodeState135 :=
  joinSelected (ps := (group135_0States ++ ([nodeState136] ++ (group135_1States ++ ([nodeState137] ++ (group135_2States ++ ([nodeState138] ++ []))))))) (codes := (readCodes 102 0x8641c71c782369c69c8231c71c786469c69c0003cf3cf0001c71c70003cf3cf0001c71c7000000a2b4d869c4980871c708708769c0874d81c70c749782349708792708708782308749792749708700008728f00028f28f00028f0870000874dc1c71c77973cf3cf7971c71c74dc3cf3cf000000c7a000000000a7a000a7aa7a000a7a000000000907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group135_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState136] from ⟨nodeBound136, True.intro⟩) (verified_append group135_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState137] from ⟨nodeBound137, True.intro⟩) (verified_append group135_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState138] from ⟨nodeBound138, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def group74_8States : List Position := (readCodes 1 0xc52).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_8 : verifiedNodes 0xffffffffcccccccc target 7 group74_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088]] (by decide +kernel)

def nodeState139 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group139_0States : List Position := (readCodes 17 0x553b62762b52652761a61661261961561161461760660560460).map (stepNumber 0xffffffffcccccccc nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_0 : verifiedNodes 0xffffffffcccccccc target 6 group139_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [1061], .cut 36 [133, 1088], .cut 35 [133, 1088], .cut 36 [133, 1088], .cut 3 [4, 166, 1120], .cut 45 [133, 1088], .cut 45 [133, 1088], .cut 96 [133, 1088], .cut 3 [2052, 166, 1120], .cut 3 [2052, 166, 1120], .cut 15 [133, 1088, 1093], .cut 108 [133, 1088], .cut 56 [133, 1088], .cut 106 [133, 1088], .cut 1 [133, 1088, 3141], .cut 106 [133, 1088], .cut 27 [133, 1088, 3141]] (by decide +kernel)

def nodeState140 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound140 : excluded 0xffffffffcccccccc target 6 nodeState140 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x3cfa2c69c82369c1c79271c782369c498498a6e0871c77971c71cf1c79361c7d261c79071c71e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group139_1States : List Position := (readCodes 4 0x763663563463).map (stepNumber 0xffffffffcccccccc nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_1 : verifiedNodes 0xffffffffcccccccc target 6 group139_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [133, 1088], .cut 27 [133, 1088], .cut 46 [133, 1088], .cut 27 [133, 1088]] (by decide +kernel)

def nodeState141 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x55ff55ff44cc44cc], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def group141_0States : List Position := (readCodes 1 0x242).map (stepNumber 0xffffffffcccccccc nodeState141)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group141_0 : verifiedNodes 0xffffffffcccccccc target 5 group141_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound141 : excluded 0xffffffffcccccccc target 6 nodeState141 :=
  joinSelected (ps := (group141_0States ++ [])) (codes := (readCodes 22 0xa6c69c86369c3cf8234970870870c71c70001c71cf1c79361c7d261c79071c71e6)) (by decide) (by decide) (by decide +kernel) (verified_append group141_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState142 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x333333330000cccc, 0x55ff55ff44cc44cc], 2459565875921979528, 3689348813882969292, 6148914690950186052, 2)

end Rowsffffffffcccccccch11

end SixInput128114
