import RowSlice0345

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState659 : Position := ([0x8c8c8c8c, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group659_0States : List Position := (readCodes 1 0x110).map (stepNumber 0xffffffffcccccccc nodeState659)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group659_0 : verifiedNodes 0xffffffffcccccccc target 6 group659_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074]] (by decide +kernel)

def nodeState660 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound660 : excluded 0xffffffffcccccccc target 6 nodeState660 :=
  joinSelected (ps := []) (codes := (readCodes 74 0x92669c0a369c0e30a39279270a30a669c0e6bab0a30e60a392749c7977974dc4dc7977974dc7974dc4dc7977974dc4dc7971d878f78f1d81d878f78f1d878f1d81d878f78f2dc2dc78f7877871d878f1e6b8fb8f69c1e6b8fb8f1e6b8f0a39079074d8b87b87797b8f78fb8f78f2dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group659_1States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState659)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group659_1 : verifiedNodes 0xffffffffcccccccc target 6 group659_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound659 : excluded 0xffffffffcccccccc target 7 nodeState659 :=
  joinSelected (ps := (group659_0States ++ ([nodeState660] ++ (group659_1States ++ [])))) (codes := (readCodes 75 0x92682469c82369c82392792782382669c866bab82386682392749c7977974dc4dc7977974dc79782b8237977974dc4dc7971d878f78f1d81d878f78f1d878f83382378f78f2dc2dc78f7877871d878f69c0a369c0e30000000e80a30a38664dc7974dc7971d878f1d878f0a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group659_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState660] from ⟨nodeBound660, True.intro⟩) (verified_append group659_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group658_1States : List Position := (readCodes 17 0xb76776765665565465964564763663563463762662562462761).map (stepNumber 0xffffffffcccccccc nodeState658)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group658_1 : verifiedNodes 0xffffffffcccccccc target 7 group658_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [2117], .cut 6 [2117, 37], .cut 34 [2117], .cut 6 [2117, 2085], .cut 34 [2117], .cut 8 [2117], .cut 77 [2117], .cut 8 [2117], .cut 55 [69], .cut 1 [2117, 1059], .cut 27 [2117], .cut 64 [2117], .cut 16 [2084, 3106], .cut 64 [2117], .cut 64 [2117, 3107], .cut 26 [2117], .cut 1 [2117, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound658 : excluded 0xffffffffcccccccc target 8 nodeState658 :=
  joinSelected (ps := (group658_0States ++ ([nodeState659] ++ (group658_1States ++ [])))) (codes := (readCodes 78 0x1c7864e3a82482369c69c823e3a82386469c69c823000823927000927927000927823000823000000bab4dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a30000000000000000000a30000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group658_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState659] from ⟨nodeBound659, True.intro⟩) (verified_append group658_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

def group401_16States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_16 : verifiedNodes 0xffffffffcccccccc target 8 group401_16States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117], .cut 66 [2117], .cut 64 [2117], .cut 64 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound401 : excluded 0xffffffffcccccccc target 9 nodeState401 :=
  joinSelected (ps := (group401_0States ++ ([nodeState402] ++ (group401_1States ++ ([nodeState437] ++ (group401_2States ++ ([nodeState444] ++ (group401_3States ++ ([nodeState456] ++ ([nodeState515] ++ (group401_4States ++ ([nodeState549] ++ (group401_5States ++ ([nodeState566] ++ (group401_6States ++ ([nodeState571] ++ ([nodeState592] ++ (group401_7States ++ ([nodeState611] ++ (group401_8States ++ ([nodeState621] ++ (group401_9States ++ ([nodeState623] ++ (group401_10States ++ ([nodeState633] ++ (group401_11States ++ ([nodeState641] ++ (group401_12States ++ ([nodeState643] ++ (group401_13States ++ ([nodeState647] ++ (group401_14States ++ ([nodeState655] ++ (group401_15States ++ ([nodeState657] ++ ([nodeState658] ++ (group401_16States ++ []))))))))))))))))))))))))))))))))))))) (codes := (readCodes 244 0x8649268240008231c71c70008239268230008641c71c700086669c69c000bab1c71c7000bab69c69c0008661c71c7000bab823823000866927866000866823823000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007978667970004dcbab4dc0004dc8664dc000797bab7970001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f86678f0002dcc762dc0002dc8662dc00078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0000e41c71c70000a39260a30000a31c71c70000e49260e30000000000000000000000a70000001c71c700000069c69c0000001c71c700000069c69c0000000000000000000000870000007977970000004dc4dc0000007977970000004dc4dc00000078f78f0000002dc2dc00000078f78f0000002dc2dc000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group401_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState402] from ⟨nodeBound402, True.intro⟩) (verified_append group401_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState437] from ⟨nodeBound437, True.intro⟩) (verified_append group401_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState444] from ⟨nodeBound444, True.intro⟩) (verified_append group401_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState456] from ⟨nodeBound456, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState515] from ⟨nodeBound515, True.intro⟩) (verified_append group401_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState549] from ⟨nodeBound549, True.intro⟩) (verified_append group401_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState566] from ⟨nodeBound566, True.intro⟩) (verified_append group401_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState571] from ⟨nodeBound571, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState592] from ⟨nodeBound592, True.intro⟩) (verified_append group401_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState611] from ⟨nodeBound611, True.intro⟩) (verified_append group401_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState621] from ⟨nodeBound621, True.intro⟩) (verified_append group401_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState623] from ⟨nodeBound623, True.intro⟩) (verified_append group401_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState633] from ⟨nodeBound633, True.intro⟩) (verified_append group401_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState641] from ⟨nodeBound641, True.intro⟩) (verified_append group401_12 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState643] from ⟨nodeBound643, True.intro⟩) (verified_append group401_13 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState647] from ⟨nodeBound647, True.intro⟩) (verified_append group401_14 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState655] from ⟨nodeBound655, True.intro⟩) (verified_append group401_15 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState657] from ⟨nodeBound657, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState658] from ⟨nodeBound658, True.intro⟩) (verified_append group401_16 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))))))))))))))))))))))))

def nodeState661 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group661_0States : List Position := (readCodes 3 0xd30930530).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_0 : verifiedNodes 0xffffffffcccccccc target 8 group661_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093], .cut 71 [], .cut 71 []] (by decide +kernel)

def nodeState662 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group662_0States : List Position := (readCodes 3 0xf50b50750).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_0 : verifiedNodes 0xffffffffcccccccc target 7 group662_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3141], .cut 1 [3141, 1094], .cut 1 [3141, 1094]] (by decide +kernel)

def nodeState663 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

end Rowsffffffffcccccccch11

end SixInput128114
