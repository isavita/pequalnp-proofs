import RowSlice0272

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group230_3States : List Position := (readCodes 5 0xc43f62e62a62d62).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_3 : verifiedNodes 0xffffffffcccccccc target 7 group230_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1060], .cut 15 [133, 1094], .cut 15 [133, 1094], .cut 34 [133, 1094], .cut 50 [133, 1094]] (by decide +kernel)

def nodeState242 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group242_0States : List Position := (readCodes 8 0x352052351051350250150050).map (stepNumber 0xffffffffcccccccc nodeState242)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group242_0 : verifiedNodes 0xffffffffcccccccc target 6 group242_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 53 [131, 1094], .cut 4 [1091, 1094], .cut 4 [1061], .cut 78 [1061], .cut 51 [133, 1094], .cut 9 [133, 1094], .cut 3 [133, 101, 1127], .cut 13 [133, 1094]] (by decide +kernel)

def nodeState243 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

def group243_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState243)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group243_0 : verifiedNodes 0xffffffffcccccccc target 5 group243_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1091, 1094, 1], .cut 78 [34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound243 : excluded 0xffffffffcccccccc target 6 nodeState243 :=
  joinSelected (ps := (group243_0States ++ [])) (codes := (readCodes 24 0x1c73cf1c73cf08728f0879237977974dca23823833823c234b3d17d17823000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group243_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group242_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState242)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group242_1 : verifiedNodes 0xffffffffcccccccc target 6 group242_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound242 : excluded 0xffffffffcccccccc target 7 nodeState242 :=
  joinSelected (ps := (group242_0States ++ ([nodeState243] ++ (group242_1States ++ [])))) (codes := (readCodes 44 0x1c78231c78631c73cf1c73cf8230008230004980870870c782308708792328f1c73cf1c73cf8234dc4dca237970874dc000a7aa7a000000d17d17000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group242_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState243] from ⟨nodeBound243, True.intro⟩) (verified_append group242_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group230_4States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_4 : verifiedNodes 0xffffffffcccccccc target 7 group230_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1094]] (by decide +kernel)

def nodeState244 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group244_0States : List Position := (readCodes 1 0x40).map (stepNumber 0xffffffffcccccccc nodeState244)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group244_0 : verifiedNodes 0xffffffffcccccccc target 6 group244_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1061]] (by decide +kernel)

def nodeState245 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444714700, 52428, 1080880403444665344, 1)

def group245_0States : List Position := (readCodes 3 0x232031130).map (stepNumber 0xffffffffcccccccc nodeState245)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group245_0 : verifiedNodes 0xffffffffcccccccc target 5 group245_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094], .cut 6 [133, 1094], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound245 : excluded 0xffffffffcccccccc target 6 nodeState245 :=
  joinSelected (ps := (group245_0States ++ [])) (codes := (readCodes 81 0x1c78231c78634980870870c78230870879231c77a01c77a0a2b823a2b8230874970874971c73c71c71cf823797797b2708708f0872877970004dc7971c729c1c72dc8232dc2dcc2308749708768f78f78f2dc0000dc797ba77971c7d171c7d182ab087866087a0f907907000d17797d17797ba7d172fa917917)) (by decide) (by decide) (by decide +kernel) (verified_append group245_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group244_1States : List Position := (readCodes 6 0x342042241141340240).map (stepNumber 0xffffffffcccccccc nodeState244)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group244_1 : verifiedNodes 0xffffffffcccccccc target 6 group244_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1094], .cut 6 [3139, 1094], .cut 9 [133, 1094], .cut 12 [133, 1094], .cut 3 [133, 101, 1127], .cut 6 [133, 3172, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound244 : excluded 0xffffffffcccccccc target 7 nodeState244 :=
  joinSelected (ps := (group244_0States ++ ([nodeState245] ++ (group244_1States ++ [])))) (codes := (readCodes 42 0x1c78231c78634980870870c782308708792369c1c769c1c7a2b823a2b82328f1c73c71c71cf823797797b274dc000a7aa7a000d17000000d17000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group244_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState245] from ⟨nodeBound245, True.intro⟩) (verified_append group244_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group230_5States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_5 : verifiedNodes 0xffffffffcccccccc target 7 group230_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [133, 1094], .cut 9 [133, 1094], .cut 8 [133, 1094], .cut 29 [129], .cut 41 [133, 1094]] (by decide +kernel)

def nodeState246 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group246_0States : List Position := (readCodes 3 0x270170070).map (stepNumber 0xffffffffcccccccc nodeState246)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group246_0 : verifiedNodes 0xffffffffcccccccc target 6 group246_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1094], .cut 15 [1061, 1060], .cut 36 [128, 1094]] (by decide +kernel)

def nodeState247 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc0000], 6196766167144333312, 52428, 6196766167144350924, 3)

def group247_0States : List Position := (readCodes 2 0x62261).map (stepNumber 0xffffffffcccccccc nodeState247)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group247_0 : verifiedNodes 0xffffffffcccccccc target 5 group247_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1094], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound247 : excluded 0xffffffffcccccccc target 6 nodeState247 :=
  joinSelected (ps := (group247_0States ++ [])) (codes := (readCodes 81 0x1c769c9261c7a6c823823a6c1c78231c78630874974970874980870870c78230870879234dc7977970001c73c71c71cf823797797a2308708f0872872dc00078f78f1c729c1c72dc8232dc2dcc230874970874970dc797ba77973eed179079071c7d171c7d182ec087866087c17797d17797ba7d173ee917917)) (by decide) (by decide) (by decide +kernel) (verified_append group247_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group246_1States : List Position := (readCodes 4 0x272172371071).map (stepNumber 0xffffffffcccccccc nodeState246)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group246_1 : verifiedNodes 0xffffffffcccccccc target 6 group246_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [1061], .cut 36 [133, 1094], .cut 45 [133, 1094], .cut 3 [133, 2085, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound246 : excluded 0xffffffffcccccccc target 7 nodeState246 :=
  joinSelected (ps := (group246_0States ++ ([nodeState247] ++ (group246_1States ++ [])))) (codes := (readCodes 36 0x3cfa6c823823a6c1c78231c7863a6e087087a6e4980870870c78230870879234dc1c7797a7a000000a7a000d17d17000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group246_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState247] from ⟨nodeBound247, True.intro⟩) (verified_append group246_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group230_6States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_6 : verifiedNodes 0xffffffffcccccccc target 7 group230_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133, 1094]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
