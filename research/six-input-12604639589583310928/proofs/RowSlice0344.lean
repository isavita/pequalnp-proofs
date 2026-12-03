import RowSlice0343

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group647_0States : List Position := (readCodes 9 0xa70670270970570170870470070).map (stepNumber 0xffffffffcccccccc nodeState647)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group647_0 : verifiedNodes 0xffffffffcccccccc target 7 group647_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 27 [2117], .cut 106 [2117], .cut 27 [3075], .cut 46 [2117], .cut 27 [3075], .cut 27 [], .cut 27 [2117], .cut 27 [3075]] (by decide +kernel)

def nodeState648 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff040c040c], 6196766166058009612, 3233857728, 6196766167144350924, 3)

def group648_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState648)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group648_0 : verifiedNodes 0xffffffffcccccccc target 6 group648_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1027, 3075], .cut 12 [1027, 3078]] (by decide +kernel)

def nodeState649 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff040c040c], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group649_0States : List Position := (readCodes 3 0x261161260).map (stepNumber 0xffffffffcccccccc nodeState649)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group649_0 : verifiedNodes 0xffffffffcccccccc target 5 group649_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 177 [1061, 2149], .cut 180 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound649 : excluded 0xffffffffcccccccc target 6 nodeState649 :=
  joinSelected (ps := (group649_0States ++ [])) (codes := (readCodes 69 0x1c769c9261c7a6c823823a6c1c78231c7863087087866a6e8261c72cf1c78238668239237974dcba77971c73c71c71cf823797797a23797ba386679778f00000078f1c778f1c71d782378f78fc2378f2dc2dc78f7877871d878f3ee0009079071c79261c79260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group649_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group648_1States : List Position := (readCodes 8 0x561161461760660560460940).map (stepNumber 0xffffffffcccccccc nodeState648)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group648_1 : verifiedNodes 0xffffffffcccccccc target 6 group648_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1059, 3073], .cut 12 [], .cut 56 [1029], .cut 12 [], .cut 56 [3077], .cut 180 [3205], .cut 177 [2116], .cut 177 [2116]] (by decide +kernel)

def nodeState650 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff040c040c, 0x55ffffff040ccccc], 6196953083034782924, 281470681795788, 6196766166058009612, 1)

def group650_0States : List Position := (readCodes 1 0x365).map (stepNumber 0xffffffffcccccccc nodeState650)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group650_0 : verifiedNodes 0xffffffffcccccccc target 5 group650_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 180 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound650 : excluded 0xffffffffcccccccc target 6 nodeState650 :=
  joinSelected (ps := (group650_0States ++ [])) (codes := (readCodes 61 0x78f1c71c71d71c79269261c7a7a78f82378fa6c823823a6c8241c78231c72dc78f2dc78f087087866a6e8261c72cf1c78238668239237877871d878f797ba7ba77971c73c71c71cf79782b823797797ba386679778f0a378fa7a)) (by decide) (by decide) (by decide +kernel) (verified_append group650_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group648_2States : List Position := (readCodes 2 0x661261).map (stepNumber 0xffffffffcccccccc nodeState648)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group648_2 : verifiedNodes 0xffffffffcccccccc target 6 group648_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 180 [133], .cut 180 [133]] (by decide +kernel)

def nodeState651 : Position := ([0xcccccccc, 0xaa000000c8c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff040c040c], 186916976773312, 281470681795788, 6196766166058009612, 2)

def group651_0States : List Position := (readCodes 1 0x161).map (stepNumber 0xffffffffcccccccc nodeState651)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group651_0 : verifiedNodes 0xffffffffcccccccc target 5 group651_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 177 [2116]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound651 : excluded 0xffffffffcccccccc target 6 nodeState651 :=
  joinSelected (ps := (group651_0States ++ [])) (codes := (readCodes 61 0x1c729c9261c7a6c823823a6c8241c78231c7097097866a6e8261c72cf1c78238668239237970dcba77971c73c71c71cf79782b823797797ba38667970001c778f1c71d778f823a6c78f78f2dc2dc78f7877871d878f78f2ec78f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group651_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group648_3States : List Position := (readCodes 25 0x765665565465764664564464763663563463753553762662562462b52852a42942a32932761).map (stepNumber 0xffffffffcccccccc nodeState648)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group648_3 : verifiedNodes 0xffffffffcccccccc target 6 group648_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 177 [68], .cut 68 [2117], .cut 8 [2117, 1060, 3073], .cut 1 [2117, 1060, 3073], .cut 40 [2117, 1060, 3073], .cut 41 [2117, 1060, 3073], .cut 106 [2117], .cut 8 [], .cut 56 [2117, 3104], .cut 8 [], .cut 80 [2116, 3104], .cut 27 [2117, 3108, 1025], .cut 17 [3170], .cut 56 [2], .cut 36 [2117], .cut 56 [2050], .cut 36 [1093], .cut 1 [], .cut 1 [2117, 1060, 3073], .cut 1 [], .cut 16 [2084, 1059, 3073], .cut 56 [2117, 3104], .cut 8 [1027], .cut 26 [5], .cut 8 [2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound648 : excluded 0xffffffffcccccccc target 7 nodeState648 :=
  joinSelected (ps := (group648_0States ++ ([nodeState649] ++ (group648_1States ++ ([nodeState650] ++ (group648_2States ++ ([nodeState651] ++ (group648_3States ++ [])))))))) (codes := (readCodes 243 0x1c70001c792600069c9260009261c70001c7a6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c7a6e000087866000087866000866a6e000a6e866000826bab1c71c7bab0002cf8661c71c7bab823823866927866866823823bab927923797000797ba70004dcba7000ba77970007970001c71c77973cf3c77971c71c70003cf1cf797823797000a2b82b000823823797a2b797797866797000babba3000866866797bab79778f00078f00000000000000000078f00078f1d81c71c778f7a078f78f1c71c71d87a01d778f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f2ec0002ec0a30000a30a3000b8f2ec000b8f0e41c71c70a39260a30a31c71c70e49260e30000003ee3f00000a70a38660a30a30000a33f08668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group648_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState649] from ⟨nodeBound649, True.intro⟩) (verified_append group648_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState650] from ⟨nodeBound650, True.intro⟩) (verified_append group648_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState651] from ⟨nodeBound651, True.intro⟩) (verified_append group648_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def nodeState652 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff040c040c], 6196766166058009612, 3233857728, 6196766167144350924, 3)

def group652_0States : List Position := (readCodes 1 0x170).map (stepNumber 0xffffffffcccccccc nodeState652)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group652_0 : verifiedNodes 0xffffffffcccccccc target 6 group652_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [3075]] (by decide +kernel)

def nodeState653 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff040c040c], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group653_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState653)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group653_0 : verifiedNodes 0xffffffffcccccccc target 5 group653_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 108 [2117, 1094], .cut 14 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound653 : excluded 0xffffffffcccccccc target 6 nodeState653 :=
  joinSelected (ps := (group653_0States ++ [])) (codes := (readCodes 61 0x1c769c9261c72ec0a30a32ec1c70a31c70e32ee0e60e62ee0a61c7bab1c70a30e60a39237974dcba77971c73c71c71cf0a37977972a3797ba30e679778f00000078f1c778f1c71d70a378f78f4a378f2dc2dc78f7877871d878f3f0)) (by decide) (by decide) (by decide +kernel) (verified_append group653_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group652_1States : List Position := (readCodes 2 0x272172).map (stepNumber 0xffffffffcccccccc nodeState652)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group652_1 : verifiedNodes 0xffffffffcccccccc target 6 group652_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 108 [2117], .cut 14 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound652 : excluded 0xffffffffcccccccc target 7 nodeState652 :=
  joinSelected (ps := (group652_0States ++ ([nodeState653] ++ (group652_1States ++ [])))) (codes := (readCodes 81 0x1c769c9261c7a6c823823a6c8241c78231c7a6e866866a6e8261c7bab1c78238668239237974dcba77971c73c71c71cf79782b823797797ba386679778f00000078f1c778f1c71d778f83382378f78f2dc2dc78f7877871d878f2ec0a30a32ec1c70a31c70e30000a70a38667970a37972a378f0a378f4a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group652_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState653] from ⟨nodeBound653, True.intro⟩) (verified_append group652_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
