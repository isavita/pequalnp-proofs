import RowSlice0320

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group516_1States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffcccccccc nodeState516)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group516_1 : verifiedNodes 0xffffffffcccccccc target 6 group516_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117, 1088]] (by decide +kernel)

def nodeState518 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1077952576, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound518 : excluded 0xffffffffcccccccc target 6 nodeState518 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c92669c92682392708708786649c7977974dc4dc7977974dcba7797797ba77974dc4dc7971d878f78f1d82dc78f78f2dc1d878f78f1d878f2dc2dc78f7877871d878f69c0a3d18d180a38231e60a39079070a31e61e60a38078077970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group516_2States : List Position := (readCodes 9 0x751551741541b60760b50750350).map (stepNumber 0xffffffffcccccccc nodeState516)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group516_2 : verifiedNodes 0xffffffffcccccccc target 6 group516_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [2117], .cut 27 [2117, 1088], .cut 18 [2117, 1088], .cut 12 [1061, 3110], .cut 65 [2, 1091], .cut 12 [5, 1094], .cut 1 [2117, 32, 1127], .cut 1 [2117, 32]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound516 : excluded 0xffffffffcccccccc target 7 nodeState516 :=
  joinSelected (ps := (group516_0States ++ ([nodeState517] ++ (group516_1States ++ ([nodeState518] ++ (group516_2States ++ [])))))) (codes := (readCodes 216 0x86492682482369c69c82392682386469c69c86669c69cbab926826bab69c69c866926866bab8238238669278668668234d8bab9274d84dc92649c79769c7977979267974dc69c4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878f69c78f78f92678f1d869c1d82dc8232dc78fc3378f78f82378f2dcc332dc78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e469c69c0a39260a30a369cd180e4926d180a30000a31e68238231e60001e60a38230a31e60001e60a38660a30a3000c581e6866c582ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a30000001c70000000000000000000007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d8000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group516_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState517] from ⟨nodeBound517, True.intro⟩) (verified_append group516_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState518] from ⟨nodeBound518, True.intro⟩) (verified_append group516_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState519 : Position := ([0x40404040, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1077952576, 3233857728, 6148914690950186052, 0)

def group519_0States : List Position := (readCodes 2 0x320310).map (stepNumber 0xffffffffcccccccc nodeState519)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group519_0 : verifiedNodes 0xffffffffcccccccc target 6 group519_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1094], .cut 12 [2053, 1094]] (by decide +kernel)

def nodeState520 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1077952576, 1085102592520621068, 1)

def group520_0States : List Position := (readCodes 5 0x151360160340140).map (stepNumber 0xffffffffcccccccc nodeState520)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group520_0 : verifiedNodes 0xffffffffcccccccc target 5 group520_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [2117, 1088], .cut 27 [1093, 2150, 1120], .cut 18 [1088, 2150, 1120], .cut 1 [2117, 32, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound520 : excluded 0xffffffffcccccccc target 6 nodeState520 :=
  joinSelected (ps := (group520_0States ++ [])) (codes := (readCodes 77 0x82469c82369c1c71c769c86682386682392349c7977974dc4dc7977974dcba3797797a661d878f78f1d82dc78f78f2dc1d878f78f1d87877871d878f69c0a369c0e30a38230000a70a30a38667970a37972a378f0a378f4a300069c00069c0870008660008667974dc7974dc78f2dc78f2dc807)) (by decide) (by decide) (by decide +kernel) (verified_append group520_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group519_1States : List Position := (readCodes 4 0x162371171360).map (stepNumber 0xffffffffcccccccc nodeState519)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group519_1 : verifiedNodes 0xffffffffcccccccc target 6 group519_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 27 [2117, 1088], .cut 18 [2117, 1088], .cut 1 [2117, 32, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound519 : excluded 0xffffffffcccccccc target 7 nodeState519 :=
  joinSelected (ps := (group519_0States ++ ([nodeState520] ++ (group519_1States ++ [])))) (codes := (readCodes 74 0x82469c82369c69c82669c86682386682392349c7977974dc4dc7977974dc7974dc4dc7971d878f78f1d82dc78f78f2dc78f2dc2dc78f7877871d878f69c0a369c0e30a38230000a70a38667970a37972a378f0a378f4a300069c0001c70000007974dc7974dc78f1d878f1d8000000)) (by decide) (by decide) (by decide +kernel) (verified_append group519_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState520] from ⟨nodeBound520, True.intro⟩) (verified_append group519_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState521 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group521_0States : List Position := (readCodes 17 0x662562462761661561461760660560460650450740540730530).map (stepNumber 0xffffffffcccccccc nodeState521)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group521_0 : verifiedNodes 0xffffffffcccccccc target 6 group521_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1058, 1059], .cut 12 [1061, 1062], .cut 1 [1061, 2150, 1088], .cut 1 [2117, 1056], .cut 17 [1058], .cut 46 [2117, 1088], .cut 26 [2117, 1088], .cut 1 [2117, 1088, 1095], .cut 12 [1061], .cut 1 [2117, 1088, 3143], .cut 15 [2117, 1088], .cut 46 [2117, 1088], .cut 15 [2117, 1088], .cut 174 [2117, 1088], .cut 41 [2117, 1088], .cut 46 [2117, 1088], .cut 41 [2117, 1088]] (by decide +kernel)

def nodeState522 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x55005500c400c400, 0x5555555544444444], 6124988955000620032, 71777214291247308, 6148914693106091204, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound522 : excluded 0xffffffffcccccccc target 6 nodeState522 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c78231c7863823a2ba2b8238261c7bab1c7866babbab8668238660870877971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group521_1States : List Position := (readCodes 14 0xb65765764664564464654454763663563463753553).map (stepNumber 0xffffffffcccccccc nodeState521)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group521_1 : verifiedNodes 0xffffffffcccccccc target 6 group521_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 1 [2, 2150, 1120], .cut 36 [2117, 1088], .cut 1 [2050, 2150, 1120], .cut 36 [2117, 1088], .cut 17 [1058], .cut 46 [2117, 1088], .cut 64 [2117, 1088], .cut 66 [2117, 1088, 1089], .cut 1 [2049, 2150, 1120], .cut 18 [2117, 1088], .cut 12 [2053, 1094], .cut 27 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound521 : excluded 0xffffffffcccccccc target 7 nodeState521 :=
  joinSelected (ps := (group521_0States ++ ([nodeState522] ++ (group521_1States ++ [])))) (codes := (readCodes 243 0x69c8640008648230008238230008238640008648641c71c78230008238231c71c7864000864866000866bab000babbab000bab866000866866000866bab1c71c7bab000bab8661c71c7bab823823866927866866823087bab9270874dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7972dc0002dc78f00078f78f00078f2dc0002dc1d81c71c778f7a078f78f1c71c71d87a01d72dc8232dc78fc3378f78f82378f2dcc332dc78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e49070009079070009070e40000e40e41c71c79070009079071c71c70e4000d180a3000b8f9078239079070009070a38230a39070009070a38660a30a3000807907866807b0f797b07907ba7907907797907b0fba790fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group521_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState522] from ⟨nodeBound522, True.intro⟩) (verified_append group521_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState523 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group523_0States : List Position := (readCodes 3 0x151370260).map (stepNumber 0xffffffffcccccccc nodeState523)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group523_0 : verifiedNodes 0xffffffffcccccccc target 6 group523_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 12 [1061, 3110], .cut 1 [2117, 1094, 1089]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
