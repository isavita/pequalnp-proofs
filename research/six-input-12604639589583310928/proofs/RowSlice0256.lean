import RowSlice0255

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group74_6States : List Position := (readCodes 1 0xc42).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_6 : verifiedNodes 0xffffffffcccccccc target 7 group74_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [133, 1088]] (by decide +kernel)

def nodeState128 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444], 3746770585318640844, 71777214291247308, 3689348813882969292, 1)

def group128_0States : List Position := (readCodes 16 0xb52752b42642b51751351651551851451051750650550450).map (stepNumber 0xffffffffcccccccc nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_0 : verifiedNodes 0xffffffffcccccccc target 6 group128_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088], .cut 1 [133, 1088, 1191], .cut 0 [1061], .cut 1 [133, 1088, 3239], .cut 105 [133, 1088], .cut 105 [133, 1088], .cut 105 [133, 1088], .cut 1 [133, 1088, 1190], .cut 9 [133, 1088], .cut 1 [133, 1088, 3238], .cut 1 [133, 1088, 3238], .cut 105 [133, 1088], .cut 8 [133, 1088], .cut 90 [133, 1088], .cut 81 [133, 1088], .cut 90 [133, 1088]] (by decide +kernel)

def nodeState129 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group129_0States : List Position := (readCodes 2 0x64161).map (stepNumber 0xffffffffcccccccc nodeState129)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group129_0 : verifiedNodes 0xffffffffcccccccc target 5 group129_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133, 1088, 1029], .cut 90 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound129 : excluded 0xffffffffcccccccc target 6 nodeState129 :=
  joinSelected (ps := (group129_0States ++ [])) (codes := (readCodes 42 0x3c74dc7977970001c77971c7798c7a823823a641c78231c786382b86e087087a664980870870c7ba308708769749708708749787a87a000a7a1ee9079073e6)) (by decide) (by decide) (by decide +kernel) (verified_append group129_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group128_1States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_1 : verifiedNodes 0xffffffffcccccccc target 6 group128_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133, 1088, 1029]] (by decide +kernel)

def nodeState130 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30f030f000c0c0c, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 220398269724625932, 1085102592520621068, 3746770585318640844, 0)

def group130_0States : List Position := (readCodes 2 0x331031).map (stepNumber 0xffffffffcccccccc nodeState130)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group130_0 : verifiedNodes 0xffffffffcccccccc target 5 group130_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1088], .cut 6 [133, 1088, 1029, 5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound130 : excluded 0xffffffffcccccccc target 6 nodeState130 :=
  joinSelected (ps := (group130_0States ++ [])) (codes := (readCodes 29 0x1c769c1c769c69c1c769c1c7e3a1c7e3a1c78239278239270877974dcc7a797000a7aa7a0009074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group130_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group128_2States : List Position := (readCodes 2 0x653553).map (stepNumber 0xffffffffcccccccc nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_2 : verifiedNodes 0xffffffffcccccccc target 6 group128_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [133, 1088], .cut 38 [133, 1088]] (by decide +kernel)

def nodeState131 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30f030f000c0c0c0, 0x333333330000cccc, 0x5555555544444444], 3526372315594014912, 1085102592520621068, 3746770585318640844, 3)

def group131_0States : List Position := (readCodes 3 0x142241141).map (stepNumber 0xffffffffcccccccc nodeState131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group131_0 : verifiedNodes 0xffffffffcccccccc target 5 group131_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088], .cut 9 [68, 166, 1120], .cut 85 [133, 1088, 1029]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound131 : excluded 0xffffffffcccccccc target 6 nodeState131 :=
  joinSelected (ps := (group131_0States ++ [])) (codes := (readCodes 29 0x1c769c1c769c1c769c1c769c92782392782369c1c769c1c70877977970004dca7a000000a7a4b39079074b3)) (by decide) (by decide) (by decide +kernel) (verified_append group131_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group128_3States : List Position := (readCodes 2 0xb54754).map (stepNumber 0xffffffffcccccccc nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_3 : verifiedNodes 0xffffffffcccccccc target 6 group128_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2083, 166, 1120], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState132 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1155115500444444, 0x333333330000cccc, 0x5555555544444444], 1248923528439546948, 3746770585318640844, 6148914690950186052, 0)

def group132_0States : List Position := (readCodes 3 0x142241141).map (stepNumber 0xffffffffcccccccc nodeState132)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group132_0 : verifiedNodes 0xffffffffcccccccc target 5 group132_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 93 [1124, 166, 1120], .cut 9 [2052, 166, 1120], .cut 90 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound132 : excluded 0xffffffffcccccccc target 6 nodeState132 :=
  joinSelected (ps := (group132_0States ++ [])) (codes := (readCodes 21 0x1c78238648238644d80870874d87977970004dca7a000000a7a1e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group132_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group128_4States : List Position := (readCodes 1 0x965).map (stepNumber 0xffffffffcccccccc nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_4 : verifiedNodes 0xffffffffcccccccc target 6 group128_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [133, 1088]] (by decide +kernel)

def nodeState133 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x22aa22aa00888888, 0x333333330000cccc, 0x5555555544444444], 2497847056879093896, 3746770585318640844, 6148914690950186052, 2)

def group133_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState133)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group133_0 : verifiedNodes 0xffffffffcccccccc target 5 group133_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [128, 166, 1120], .cut 93 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound133 : excluded 0xffffffffcccccccc target 6 nodeState133 :=
  joinSelected (ps := (group133_0States ++ [])) (codes := (readCodes 21 0x1c78648238648230874d84d80877974dcc7a797000a7aa7a0009071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group133_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState134 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4400440044000000, 0x5555555544444444], 4899991162510639104, 3746770585318640844, 6148914690950186052, 3)

def group134_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState134)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group134_0 : verifiedNodes 0xffffffffcccccccc target 5 group134_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 92 [133, 1088, 1094], .cut 9 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound134 : excluded 0xffffffffcccccccc target 6 nodeState134 :=
  joinSelected (ps := (group134_0States ++ [])) (codes := (readCodes 15 0x69ca2b087babbab087797a7a000000a7a9076bb6bb907)) (by decide) (by decide) (by decide +kernel) (verified_append group134_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound128 : excluded 0xffffffffcccccccc target 7 nodeState128 :=
  joinSelected (ps := (group128_0States ++ ([nodeState129] ++ (group128_1States ++ ([nodeState130] ++ (group128_2States ++ ([nodeState131] ++ (group128_3States ++ ([nodeState132] ++ (group128_4States ++ ([nodeState133] ++ ([nodeState134] ++ [])))))))))))) (codes := (readCodes 108 0x1c71c700069c69c0001c71c700069c69c8641c71c782369c69c8231c71c786469c69c000000a2b4d869c4980871c708708769c0874d81c70c7bab000bab087000087087000087bab000bab497823497087927087087823087497927497c7a1c71c70003cf3c70001c71c7c7a3cf1cf000000797000823823c7a000c7a000000000a7a000a7aa7a000a7a0000000006bb0006bb9070009079070009076bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group128_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState129] from ⟨nodeBound129, True.intro⟩) (verified_append group128_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState130] from ⟨nodeBound130, True.intro⟩) (verified_append group128_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState131] from ⟨nodeBound131, True.intro⟩) (verified_append group128_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState132] from ⟨nodeBound132, True.intro⟩) (verified_append group128_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState133] from ⟨nodeBound133, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState134] from ⟨nodeBound134, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
