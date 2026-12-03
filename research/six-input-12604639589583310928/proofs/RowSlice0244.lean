import RowSlice0243

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group48_0States : List Position := (readCodes 3 0x353331031).map (stepNumber 0xffffffffcccccccc nodeState48)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group48_0 : verifiedNodes 0xffffffffcccccccc target 6 group48_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2148, 1125], .cut 6 [3139, 166, 1152], .cut 3 [67]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound48 : excluded 0xffffffffcccccccc target 7 nodeState48 :=
  joinSelected (ps := (group48_0States ++ [])) (codes := (readCodes 51 0x8241c78231c71c77a01c77a082392782392769c0870870c70879278230874973cf1c73cf1c7a2b823a2b82300028f08728f0871c73cf1c73cf797a2b8237974dc0002dc2dc0000a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group48_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group2_10States : List Position := (readCodes 5 0xc62f52e52d52c52).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_10 : verifiedNodes 0xffffffffcccccccc target 7 group2_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1120], .cut 1 [133, 1120], .cut 40 [133, 1120], .cut 1 [133, 1120], .cut 41 [133, 1120]] (by decide +kernel)

def nodeState49 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group49_0States : List Position := (readCodes 2 0x271171).map (stepNumber 0xffffffffcccccccc nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_0 : verifiedNodes 0xffffffffcccccccc target 6 group49_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133, 1120], .cut 3 [2052, 166, 1152]] (by decide +kernel)

def nodeState50 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound50 : excluded 0xffffffffcccccccc target 6 nodeState50 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x2cfa2c69c82369c82308792608769c498498a6e08792608749749882682349808728708708f0874870872dc0879260870a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group49_1States : List Position := (readCodes 2 0x373073).map (stepNumber 0xffffffffcccccccc nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_1 : verifiedNodes 0xffffffffcccccccc target 6 group49_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [133, 1120], .cut 27 [133, 1120]] (by decide +kernel)

def nodeState51 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x50f050f040c44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 364515656890860748, 1085102592520670412, 6196766167144350924, 0)

def group51_0States : List Position := (readCodes 2 0x132131).map (stepNumber 0xffffffffcccccccc nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_0 : verifiedNodes 0xffffffffcccccccc target 5 group51_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 46 [1092], .cut 55 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound51 : excluded 0xffffffffcccccccc target 6 nodeState51 :=
  joinSelected (ps := (group51_0States ++ [])) (codes := (readCodes 28 0x8241c78231c71c73cf1c77a0823927823927087497087a6e7974dc00079778f78f0002dcb8fb8f0a32ec)) (by decide) (by decide) (by decide +kernel) (verified_append group51_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group49_2States : List Position := (readCodes 3 0x374274174).map (stepNumber 0xffffffffcccccccc nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_2 : verifiedNodes 0xffffffffcccccccc target 6 group49_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [3075], .cut 27 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound49 : excluded 0xffffffffcccccccc target 7 nodeState49 :=
  joinSelected (ps := (group49_0States ++ ([nodeState50] ++ (group49_1States ++ ([nodeState51] ++ (group49_2States ++ [])))))) (codes := (readCodes 45 0x3cfa6c823823a6c8241c78231c70000000000001c79261c79268239278239270000870870000000870870c70879278230874974dc1c77972dc0000002dc2ec0a30a32ec)) (by decide) (by decide) (by decide +kernel) (verified_append group49_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState50] from ⟨nodeBound50, True.intro⟩) (verified_append group49_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState51] from ⟨nodeBound51, True.intro⟩) (verified_append group49_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group2_11States : List Position := (readCodes 1 0xe62).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_11 : verifiedNodes 0xffffffffcccccccc target 7 group2_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133, 1120]] (by decide +kernel)

def nodeState52 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group52_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_0 : verifiedNodes 0xffffffffcccccccc target 6 group52_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1120], .cut 3 [2052, 166, 1152]] (by decide +kernel)

def nodeState53 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound53 : excluded 0xffffffffcccccccc target 6 nodeState53 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x8728f28f08782369ca2b69c8230879260874986a069c4980879260874974988268234980872c708728f0874870872dc0879260870a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group52_1States : List Position := (readCodes 4 0x364264164064).map (stepNumber 0xffffffffcccccccc nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_1 : verifiedNodes 0xffffffffcccccccc target 6 group52_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [3075], .cut 57 [2115], .cut 58 [], .cut 55 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound52 : excluded 0xffffffffcccccccc target 7 nodeState52 :=
  joinSelected (ps := (group52_0States ++ ([nodeState53] ++ (group52_1States ++ [])))) (codes := (readCodes 43 0x3cf8241c78231c7823a2ba2b8231c79261c79260000000000008239278239270000870870c708728f28f0870879278230874977972dc0000002dc0a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group52_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState53] from ⟨nodeBound53, True.intro⟩) (verified_append group52_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group2_12States : List Position := (readCodes 13 0xe63d63c63863f53e53a53d53953c53f43b43743).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_12 : verifiedNodes 0xffffffffcccccccc target 7 group2_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 24 [133, 1120], .cut 24 [133, 1120], .cut 24 [133, 1120], .cut 25 [133, 1120], .cut 25 [133, 1120], .cut 24 [133, 1120], .cut 26 [133, 1120], .cut 26 [133, 1120], .cut 27 [133, 1120], .cut 47 [1092]] (by decide +kernel)

def nodeState54 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group54_0States : List Position := (readCodes 2 0x950450).map (stepNumber 0xffffffffcccccccc nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_0 : verifiedNodes 0xffffffffcccccccc target 6 group54_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [2178], .cut 59 [133, 1120]] (by decide +kernel)

def nodeState55 : Position := ([0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group55_0States : List Position := (readCodes 2 0xb30830).map (stepNumber 0xffffffffcccccccc nodeState55)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group55_0 : verifiedNodes 0xffffffffcccccccc target 5 group55_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [69, 166, 1152], .cut 33 [3141, 166, 1152]] (by decide +kernel)

def nodeState56 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def nodeState57 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

end Rowsffffffffcccccccch11

end SixInput128114
