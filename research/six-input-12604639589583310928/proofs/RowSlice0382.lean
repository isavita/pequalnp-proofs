import RowSlice0381

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState860 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0f0c0f080c080c, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 868926511804844044, 1085102592520621068, 3674993372168209408, 2)

def group860_0States : List Position := (readCodes 2 0x363163).map (stepNumber 0xffffffffcccccccc nodeState860)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group860_0 : verifiedNodes 0xffffffffcccccccc target 5 group860_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088, 1092], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound860 : excluded 0xffffffffcccccccc target 6 nodeState860 :=
  joinSelected (ps := (group860_0States ++ [])) (codes := (readCodes 33 0x1c71c7823863a2e28f28f92682328f28f9270009260009268239278239270877974dc4dc79778f2dc2dc78f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (verified_append group860_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group857_2States : List Position := (readCodes 7 0xb64a64964864b54754743).map (stepNumber 0xffffffffcccccccc nodeState857)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group857_2 : verifiedNodes 0xffffffffcccccccc target 6 group857_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5, 1088], .cut 81 [5, 1088], .cut 8 [5, 1088], .cut 1 [5, 1088, 3077], .cut 1 [5, 1088], .cut 1 [5, 1088], .cut 154 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound857 : excluded 0xffffffffcccccccc target 7 nodeState857 :=
  joinSelected (ps := (group857_0States ++ ([nodeState858] ++ (group857_1States ++ ([nodeState859] ++ ([nodeState860] ++ (group857_2States ++ []))))))) (codes := (readCodes 102 0x8649261c7823bb01c7823926823864bb0863000b2eb2e000926926000b2eb2e000926926000000a2b4d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d808700008728f00028f28f00028f0870000874dc9264dcba7b2eba7ba79269264dcb2e4dc0000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group857_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState858] from ⟨nodeBound858, True.intro⟩) (verified_append group857_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState859] from ⟨nodeBound859, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState860] from ⟨nodeBound860, True.intro⟩) (verified_append group857_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def group819_7States : List Position := (readCodes 1 0xc52).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_7 : verifiedNodes 0xffffffffcccccccc target 7 group819_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [5, 1088]] (by decide +kernel)

def nodeState861 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group861_0States : List Position := (readCodes 13 0x553b62762b52652761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState861)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group861_0 : verifiedNodes 0xffffffffcccccccc target 6 group861_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 36 [3232, 1088], .cut 35 [1061], .cut 36 [3232, 1088], .cut 3 [4, 38, 1120], .cut 45 [2053, 1088], .cut 3 [2052, 38, 1120], .cut 108 [5, 1088], .cut 56 [5, 1088], .cut 106 [2053, 1088], .cut 1 [5, 1088, 3141], .cut 106 [2053, 1088], .cut 27 [2053, 1088, 3141]] (by decide +kernel)

def nodeState862 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound862 : excluded 0xffffffffcccccccc target 6 nodeState862 :=
  joinSelected (ps := []) (codes := (readCodes 26 0xb2e69c69c823a6b1c71c7926823a2e4d84d8a6e087926797797b261d878f78f1d80e39079070e3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group861_1States : List Position := (readCodes 12 0xb65765764664564464654454763663563463).map (stepNumber 0xffffffffcccccccc nodeState861)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group861_1 : verifiedNodes 0xffffffffcccccccc target 6 group861_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [5, 1088], .cut 27 [2053, 1088], .cut 46 [3232, 1088], .cut 27 [2053, 1088], .cut 64 [5, 1088, 1093], .cut 64 [5, 1088, 1093], .cut 1 [5, 1088], .cut 1 [5, 1088, 1093], .cut 1 [5, 1088], .cut 121 [1061], .cut 1 [2051, 38, 1120], .cut 56 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound861 : excluded 0xffffffffcccccccc target 7 nodeState861 :=
  joinSelected (ps := (group861_0States ++ ([nodeState862] ++ (group861_1States ++ [])))) (codes := (readCodes 96 0xb2ea6c000a6c823000823823000823a6c000a6c8649261c78230001c7823926823864000863a6e000a6e087000087087000087a6e000a6e4d80004d80879260870870000874d89264d84d88234d80879270870878230874d89274d80000004dc0009269267970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec9070009079070009072ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group861_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState862] from ⟨nodeBound862, True.intro⟩) (verified_append group861_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group819_8States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_8 : verifiedNodes 0xffffffffcccccccc target 7 group819_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5, 1088]] (by decide +kernel)

def nodeState863 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group863_0States : List Position := (readCodes 15 0x563753653553453952552751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState863)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group863_0 : verifiedNodes 0xffffffffcccccccc target 6 group863_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 9 [5, 1088], .cut 112 [1061], .cut 9 [5, 1088], .cut 3 [4, 38, 1120], .cut 34 [5, 1088], .cut 3 [2052, 38, 1120], .cut 34 [5, 1088], .cut 1 [5, 1088, 1093], .cut 106 [2053, 1088], .cut 26 [5, 1088], .cut 58 [2053, 1088], .cut 26 [5, 1088], .cut 55 [5, 1088], .cut 27 [2053, 1088, 1093]] (by decide +kernel)

def nodeState864 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group864_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState864)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group864_0 : verifiedNodes 0xffffffffcccccccc target 5 group864_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound864 : excluded 0xffffffffcccccccc target 6 nodeState864 :=
  joinSelected (ps := (group864_0States ++ [])) (codes := (readCodes 25 0x926b2e00092669c69ca2b8231c71c79268230874dc92e9264dc1d878f78f1d80e39079070e3)) (by decide) (by decide) (by decide +kernel) (verified_append group864_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group863_1States : List Position := (readCodes 8 0xb65765664464754654554454).map (stepNumber 0xffffffffcccccccc nodeState863)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group863_1 : verifiedNodes 0xffffffffcccccccc target 6 group863_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 202 [5, 1088], .cut 203 [5, 1088], .cut 202 [5, 1088], .cut 9 [5, 1088], .cut 64 [5, 1088, 3141], .cut 64 [5, 1088, 3141], .cut 41 [5, 1088], .cut 1 [3, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound863 : excluded 0xffffffffcccccccc target 7 nodeState863 :=
  joinSelected (ps := (group863_0States ++ ([nodeState864] ++ (group863_1States ++ [])))) (codes := (readCodes 90 0xb2e8649261c78230001c7823926823864000863823000823a2b000a2ba2b000a2b8230008234d80004d80879260870870000874d89264d808700008728f00028f28f00028f0870000874d88234d80879270870878230874d89274d80000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group863_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState864] from ⟨nodeBound864, True.intro⟩) (verified_append group863_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState865 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030304040404, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 217020518531073028, 1085102592520621068, 3689348815028241476, 0)

def group865_0States : List Position := (readCodes 13 0x432731631531431730a30630230930530130430).map (stepNumber 0xffffffffcccccccc nodeState865)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group865_0 : verifiedNodes 0xffffffffcccccccc target 6 group865_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [5, 1088, 4], .cut 24 [1061, 38, 1120], .cut 24 [1061, 38, 1120], .cut 25 [5, 1088, 4], .cut 26 [5, 1088], .cut 26 [5, 1088], .cut 204 [5, 1088], .cut 1 [65, 38, 1120], .cut 6 [5, 1088], .cut 117 [5, 1088], .cut 6 [5, 1088], .cut 6 [5, 1088, 4], .cut 8 [5, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
