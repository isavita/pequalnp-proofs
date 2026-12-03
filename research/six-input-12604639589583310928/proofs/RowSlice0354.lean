import RowSlice0353

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group697_0States : List Position := (readCodes 8 0xb41841750550b40740730530).map (stepNumber 0xffffffffcccccccc nodeState697)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group697_0 : verifiedNodes 0xffffffffcccccccc target 5 group697_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1126, 1127], .cut 1 [2117, 1094], .cut 12 [5, 1120], .cut 16 [4, 1088, 102], .cut 27 [2117, 1126, 1127], .cut 18 [2117, 1121, 1127], .cut 67 [2050, 1094], .cut 20 [2050, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound697 : excluded 0xffffffffcccccccc target 6 nodeState697 :=
  joinSelected (ps := (group697_0States ++ [])) (codes := (readCodes 171 0xe469c69c0a3bb00a30a369c69c0e4bb00e30e669c1c7bab9261c7bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dcba70a30a37972ab7977970a3797ba72ab2a3ba70e6ba3797bab7977970e6797ba7bab2e61d89261d878f69c78f78f92678f1d869c1d80000a30a378f4b378f78f0a378f0004b34a31d80e61d878f4f678f78f0e678f1d84f61d878fba77871d87977871d8ba71d878f79778f1e60000c708769c0870870000871e669cd180000001e81e60009070870e60870870000871e60e64d828f7972870874dc08708779708728f4dc08f49778f4870872dc08708778f0874972dc097)) (by decide) (by decide) (by decide +kernel) (verified_append group697_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState698 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group698_0States : List Position := (readCodes 3 0x141350340).map (stepNumber 0xffffffffcccccccc nodeState698)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group698_0 : verifiedNodes 0xffffffffcccccccc target 5 group698_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061], .cut 16 [4, 1088, 102], .cut 1 [2117, 1126, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound698 : excluded 0xffffffffcccccccc target 6 nodeState698 :=
  joinSelected (ps := (group698_0States ++ [])) (codes := (readCodes 67 0x69c82369c8631c71c769c86682386682392349c7977974dc823797797a23ba3797797a661d878f78f1d882378f78fc231d878f78f1d87877871d878f69c92669ce1c0a30e60e60008660c708708769c0000000870874d828708708708f487087087097807)) (by decide) (by decide) (by decide +kernel) (verified_append group698_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState699 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group699_0States : List Position := (readCodes 1 0x140).map (stepNumber 0xffffffffcccccccc nodeState699)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group699_0 : verifiedNodes 0xffffffffcccccccc target 5 group699_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound699 : excluded 0xffffffffcccccccc target 6 nodeState699 :=
  joinSelected (ps := (group699_0States ++ [])) (codes := (readCodes 74 0x69c0a369c0e31c71c769c9260a39270a392769c92669c9260a39270a39270e649c7977974dc0a37977972a3ba7797797ba77974dc4dc7971d878f78f1d80a378f78f4a31d878f78f1d878f2dc2dc78f7877871d878f1e669cd18d181e89070001e60877974dc7974dc78f2dc78f2dc)) (by decide) (by decide) (by decide +kernel) (verified_append group699_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group695_1States : List Position := (readCodes 25 0xb53853b43743742642542442b51851741641541441a60960b50750740a40640940540140440).map (stepNumber 0xffffffffcccccccc nodeState695)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group695_1 : verifiedNodes 0xffffffffcccccccc target 6 group695_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 1 [1093, 1094], .cut 1 [1093, 1094], .cut 27 [1093, 1094], .cut 36 [2112, 1094], .cut 27 [1093, 1094], .cut 1 [3141, 1094], .cut 1 [5, 1120], .cut 1 [5, 1120, 1127], .cut 36 [3232, 1120, 1127], .cut 35 [1093, 1094], .cut 33 [68, 1094], .cut 34 [1092, 1094], .cut 33 [2116, 1094], .cut 34 [3140, 1094], .cut 29 [1, 1120], .cut 29 [1, 1120], .cut 8 [1061], .cut 55 [1061], .cut 8 [1061], .cut 55 [1061], .cut 26 [5, 1094], .cut 62 [1061], .cut 29 [1, 1120], .cut 29 [1, 1120]] (by decide +kernel)

def group695_2States : List Position := (readCodes 10 0xb64a64964864b54a54954854b63863).map (stepNumber 0xffffffffcccccccc nodeState695)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group695_2 : verifiedNodes 0xffffffffcccccccc target 6 group695_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1120, 1127], .cut 27 [1093, 1094], .cut 172 [1061], .cut 24 [1061, 1126], .cut 25 [3141, 1094], .cut 118 [2112, 1094], .cut 26 [5, 1094], .cut 1 [1061, 1059], .cut 1 [2050, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound695 : excluded 0xffffffffcccccccc target 7 nodeState695 :=
  joinSelected (ps := ([nodeState696] ++ (group695_0States ++ ([nodeState697] ++ ([nodeState698] ++ ([nodeState699] ++ (group695_1States ++ (group695_2States ++ [])))))))) (codes := (readCodes 234 0x86469c69c823bb082382369c69c864bb086300069c1c70009261c700069c69c00092692600082382300092792700082382300092792700069c69c08792608708769c0870009260c70008238230879270870878230870009279270000004d84dc92649c79769c7977979267974dc69c4dcba7823823797a2b797797823797ba7a2ba23ba7000ba7797000797797000797ba7000ba77970870874dc28f08f4dc08708779728f2871d89261d878f69c78f78f92678f1d869c1d800082382378fc3378f78f82378f000c33c231d80001d878f00078f78f00078f1d80001d878f0870872dc4970972dc08708778f49748778fba77871d87977871d8ba71d878f79778f1e669c69c00092692600069cd181e6926d180000000a31e60009070000009070000000001e60001e61e60870870000000000000870871e60008073ee7977971e6ba71e61e67977973eeba7c5c00078f78f1e6a7a1e61e678f78f000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState696] from ⟨nodeBound696, True.intro⟩) (verified_append group695_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState697] from ⟨nodeBound697, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState698] from ⟨nodeBound698, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState699] from ⟨nodeBound699, True.intro⟩) (verified_append group695_1 (verified_append group695_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group690_2States : List Position := (readCodes 20 0xc32f61761e61a61d61961561f60b60760f50b50750350f40b40e40a40d40).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_2 : verifiedNodes 0xffffffffcccccccc target 7 group690_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1061], .cut 62 [1061], .cut 62 [1061], .cut 26 [1061], .cut 62 [1061], .cut 16 [2052], .cut 35 [], .cut 16 [2052], .cut 62 [1061], .cut 72 [1061], .cut 1 [1061, 3110], .cut 72 [1061], .cut 36 [3232, 1094], .cut 36 [3232, 1094], .cut 36 [3232, 1094], .cut 35 [1061], .cut 35 [1061], .cut 72 [1061], .cut 72 [1061], .cut 3 [5, 1094]] (by decide +kernel)

def nodeState700 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group700_0States : List Position := (readCodes 3 0x240140040).map (stepNumber 0xffffffffcccccccc nodeState700)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group700_0 : verifiedNodes 0xffffffffcccccccc target 6 group700_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5, 1094], .cut 34 [1124, 1094], .cut 34 [1061]] (by decide +kernel)

def nodeState701 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589751908488, 1145324612, 72057589756382412, 3)

def nodeState702 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound702 : excluded 0xffffffffcccccccc target 5 nodeState702 :=
  joinSelected (ps := []) (codes := (readCodes 57 0x918823918fa04d80870874d88230870879239189171c71c78239179174a38170874d8087918797797b18f97797797a2308708f0872877974dc9177971d878f78f1d8f8f08709708748778f9179079077877871d878f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group701_0States : List Position := (readCodes 1 0x330).map (stepNumber 0xffffffffcccccccc nodeState701)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group701_0 : verifiedNodes 0xffffffffcccccccc target 5 group701_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [3205, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound701 : excluded 0xffffffffcccccccc target 6 nodeState701 :=
  joinSelected (ps := ([nodeState702] ++ (group701_0States ++ []))) (codes := (readCodes 81 0x69c82369c8634d80870874d882308708792392669c1c71c7823e3b823e3b4d80874d808749c79779769c823797797a2308708f0872877974dcba77971d878f78f1d882378f78fc2308709708748778f1d81d878f7877871d878f69c926d18d180e40870e6087c580001e6907907797f177973e678ff0f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState702] from ⟨nodeBound702, True.intro⟩) (verified_append group701_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
