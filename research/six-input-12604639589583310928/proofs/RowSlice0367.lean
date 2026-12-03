import RowSlice0366

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group766_1 : verifiedNodes 0xffffffffcccccccc target 7 group766_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 193 [2050, 1094], .cut 46 [1061], .cut 46 [1061], .cut 26 [1061], .cut 1 [2, 1094], .cut 26 [1061], .cut 46 [1061], .cut 46 [1061], .cut 36 [1061], .cut 46 [1061], .cut 36 [1061], .cut 36 [64, 1094], .cut 29 [2050], .cut 46 [1061], .cut 27 [1061], .cut 1 [1061, 1059], .cut 27 [1061], .cut 26 [1061], .cut 26 [1061], .cut 26 [1061], .cut 29 [2050], .cut 36 [64, 1094], .cut 46 [1061], .cut 46 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound766 : excluded 0xffffffffcccccccc target 8 nodeState766 :=
  joinSelected (ps := (group766_0States ++ (group766_1States ++ []))) (codes := (readCodes 92 0x8641c71c7000823bb08230008231c71c7000864bb086400000000049800000000069c0000008648640000008238230000008648640000008238230000000004d80007970007970004dc0004dc0004dc0004dc00079700079700078f00078f0002dc0002dc0002dc0002dc00078f00078f000907000907000000000000000000000000000907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group766_0 (verified_append group766_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))

def nodeState767 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group767_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_0 : verifiedNodes 0xffffffffcccccccc target 7 group767_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1061]] (by decide +kernel)

def nodeState768 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 1077952576, 3435973836, 5787213826776645696, 0)

def group768_0States : List Position := (readCodes 6 0x261161370360350140).map (stepNumber 0xffffffffcccccccc nodeState768)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group768_0 : verifiedNodes 0xffffffffcccccccc target 6 group768_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 1094], .cut 59 [1056], .cut 36 [1061, 1126], .cut 26 [1061, 3110], .cut 18 [1061], .cut 62 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound768 : excluded 0xffffffffcccccccc target 7 nodeState768 :=
  joinSelected (ps := (group768_0States ++ [])) (codes := (readCodes 73 0x92669c82369c86382392792782349869c4d8bab8234d84d892749c7977974dc4dc7977974dc823797797a237974dc4d87971d878f78f1d81d878f78f1d882378f78fc2378f0d82dc78f7877871d878f69c6ba69ce1c1e60000000000000000007974dc7974dc78f1d878f1d8907)) (by decide) (by decide) (by decide +kernel) (verified_append group768_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group767_1States : List Position := (readCodes 2 0xd50550).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_1 : verifiedNodes 0xffffffffcccccccc target 7 group767_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 120 [1061], .cut 59 [1061]] (by decide +kernel)

def nodeState769 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group769_0States : List Position := (readCodes 25 0xb52852b61861b60a60960860b50750350b40a40940840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState769)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group769_0 : verifiedNodes 0xffffffffcccccccc target 6 group769_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1061], .cut 26 [5, 1094], .cut 33 [133, 1094], .cut 34 [1157, 1094], .cut 34 [2181, 1094], .cut 33 [3205, 1094], .cut 8 [1061], .cut 69 [1061], .cut 69 [1061], .cut 8 [1061], .cut 1 [69, 1094], .cut 36 [1088, 1094], .cut 36 [2112, 1094], .cut 1 [3141, 1094], .cut 18 [1056], .cut 62 [], .cut 62 [1061], .cut 26 [1061], .cut 1 [1061, 1062], .cut 1 [2053, 1094], .cut 26 [1061], .cut 62 [1061], .cut 18 [3232, 1094], .cut 29 [3074, 2050], .cut 29 [3074, 2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound769 : excluded 0xffffffffcccccccc target 7 nodeState769 :=
  joinSelected (ps := (group769_0States ++ [])) (codes := (readCodes 186 0x86469c69c823bb082382369c69c864bb08634d869c498bab926498bab69c69c4d89264d8bab8238234d89274d84d88234d8bab9279234dc92649c79769c7977979267974dc69c4dcba7823823797a2b797797823797ba7a2ba237974d87974dcbab4dc4dc4d84d8797bab7971d89261d878f69c78f78f92678f1d869c1d800082382378fc3378f78f82378f000c33c2378f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f00069c69c90792690790769c90700092692600069c69c00092692600069c1c70009261c70000000000004d80870008660870004d84d80008668660004dc4dc0007977970004dc4dc0007977970001d81d800078f78f0001d81d800078f78f0000001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group769_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState770 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group770_0States : List Position := (readCodes 3 0x361160350).map (stepNumber 0xffffffffcccccccc nodeState770)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group770_0 : verifiedNodes 0xffffffffcccccccc target 6 group770_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1056], .cut 36 [1061, 3174], .cut 18 [3232, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound770 : excluded 0xffffffffcccccccc target 7 nodeState770 :=
  joinSelected (ps := (group770_0States ++ [])) (codes := (readCodes 77 0x92669c82369c86382392792782349869c4d8bab8234d84d892749c7977974dc4dc7977974dc823797797a237974dc4d87971d878f78f1d81d878f78f1d882378f78fc2378f0d82dc78f7877871d878f69c907907e3a00069ce3a69ce3a0000004d88664d88664dc7974dc7971d878f1d878f1e6)) (by decide) (by decide) (by decide +kernel) (verified_append group770_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group767_2States : List Position := (readCodes 5 0x551c51451f50750).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_2 : verifiedNodes 0xffffffffcccccccc target 7 group767_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1061], .cut 18 [1061], .cut 6 [4, 1094], .cut 33 [1061, 3107], .cut 34 [1061]] (by decide +kernel)

def nodeState771 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5050ffff4040cccc, 0x5555555544444444], 5787406992930819276, 281470681795788, 5787213826776645696, 1)

def group771_0States : List Position := (readCodes 7 0x376176365371351360060).map (stepNumber 0xffffffffcccccccc nodeState771)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group771_0 : verifiedNodes 0xffffffffcccccccc target 6 group771_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1061, 3107], .cut 7 [1061, 3107], .cut 34 [1061], .cut 34 [1061, 2145], .cut 6 [2052, 1094], .cut 1 [1061, 3107, 1094], .cut 6 [2, 1094, 3140]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound771 : excluded 0xffffffffcccccccc target 7 nodeState771 :=
  joinSelected (ps := (group771_0States ++ [])) (codes := (readCodes 61 0x69c00069c1c700069c82369c863c33823823c3382392792782349869c4d84d88668664d80878234d84d892749c7977974dc4dc7977974dc4dc7977974dc823797797a237974dc4d879700078f78f69c1d800078f000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group771_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group767_3States : List Position := (readCodes 1 0x651).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_3 : verifiedNodes 0xffffffffcccccccc target 7 group767_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2052, 1094]] (by decide +kernel)

def nodeState772 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 193166154173580, 281470681795788, 5787213826776645696, 2)

def group772_0States : List Position := (readCodes 7 0x372362371171161331131).map (stepNumber 0xffffffffcccccccc nodeState772)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group772_0 : verifiedNodes 0xffffffffcccccccc target 6 group772_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1061, 3107], .cut 3 [1061, 3107], .cut 26 [1061, 1061], .cut 1 [1061, 3107, 1094], .cut 6 [1061, 3107], .cut 34 [2112, 2053, 1127], .cut 34 [2112, 2053, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound772 : excluded 0xffffffffcccccccc target 7 nodeState772 :=
  joinSelected (ps := (group772_0States ++ [])) (codes := (readCodes 60 0x7a069c82369c86382392792782349869c4d84978234d84d892749c7977974dc4dc7977974dc823797797a237974dc4d879700078f78f69c00000069c00069c0008239278239278664d88664d80007970007971d89071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group772_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
