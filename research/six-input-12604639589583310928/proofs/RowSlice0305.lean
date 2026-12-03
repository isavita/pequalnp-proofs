import RowSlice0304

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group417_2States : List Position := (readCodes 3 0xb42842a32).map (stepNumber 0xffffffffcccccccc nodeState417)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group417_2 : verifiedNodes 0xffffffffcccccccc target 6 group417_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1120], .cut 6 [2117, 166, 1120], .cut 6 [2117, 166, 1120]] (by decide +kernel)

def nodeState421 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group421_0States : List Position := (readCodes 2 0x360160).map (stepNumber 0xffffffffcccccccc nodeState421)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group421_0 : verifiedNodes 0xffffffffcccccccc target 5 group421_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1088, 1094], .cut 70 [1060, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound421 : excluded 0xffffffffcccccccc target 6 nodeState421 :=
  joinSelected (ps := (group421_0States ++ [])) (codes := (readCodes 45 0x29c1d878f78f2dc1c778f1c71d72dc8662dcc668261c7bab1c782378f82378f0dc7977972dc1c73c71c71cf78778782378f7974dc4dc7972dc0a32dc4e40002dc0002dc)) (by decide) (by decide) (by decide +kernel) (verified_append group421_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group417_3States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState417)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group417_3 : verifiedNodes 0xffffffffcccccccc target 6 group417_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound417 : excluded 0xffffffffcccccccc target 7 nodeState417 :=
  joinSelected (ps := (group417_0States ++ ([nodeState418] ++ ([nodeState419] ++ (group417_1States ++ ([nodeState420] ++ (group417_2States ++ ([nodeState421] ++ (group417_3States ++ []))))))))) (codes := (readCodes 231 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc82378fa7ac3378fa7a8238232dcc332dc0008668662dcc762dc2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c70a39260a30a31c71c70e49260e30a30000a30008238230000000000a38230a30000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b32dc2dc0a3a7a0a30a32dc2dc4b3a7a4a30001c71c700069c69c0001c71c700069c69c0000000000008238230000000000008238230000004970007977970004dc4dc0007977970004dc4dc0000000000002dc2dc0000000000002dc2dc000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group417_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState418] from ⟨nodeBound418, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState419] from ⟨nodeBound419, True.intro⟩) (verified_append group417_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState420] from ⟨nodeBound420, True.intro⟩) (verified_append group417_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState421] from ⟨nodeBound421, True.intro⟩) (verified_append group417_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group402_2States : List Position := (readCodes 19 0x951551b41a41941841b31731331a31931531131b70a70970870960560).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_2 : verifiedNodes 0xffffffffcccccccc target 7 group402_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2117], .cut 16 [2084, 128], .cut 33 [2117], .cut 27 [2117], .cut 27 [2117], .cut 33 [2117], .cut 13 [69], .cut 13 [69], .cut 13 [69], .cut 13 [69], .cut 6 [133, 3238], .cut 14 [2117], .cut 6 [133, 3238], .cut 8 [2117, 160], .cut 165 [], .cut 139 [133], .cut 162 [2117, 160], .cut 65 [130], .cut 6 [133, 1126]] (by decide +kernel)

def nodeState422 : Position := ([0xc0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group422_0States : List Position := (readCodes 7 0x751551741541b50750350).map (stepNumber 0xffffffffcccccccc nodeState422)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group422_0 : verifiedNodes 0xffffffffcccccccc target 6 group422_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [69], .cut 13 [69, 1088], .cut 65 [130, 1091], .cut 12 [133, 1094], .cut 1 [2117, 160, 1127], .cut 1 [2117, 160]] (by decide +kernel)

def nodeState423 : Position := ([0xc0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound423 : excluded 0xffffffffcccccccc target 6 nodeState423 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x1c769c1c769c69c1c769c1c78238660970971c729c1c72dc2dca7a8232dc8662dc2dcbbb1c73c71c71cf82382b823a23ba3ba3866a667972dc9179176ab78f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group422_1States : List Position := (readCodes 3 0xb42842a32).map (stepNumber 0xffffffffcccccccc nodeState422)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group422_1 : verifiedNodes 0xffffffffcccccccc target 6 group422_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1121], .cut 6 [133, 2150, 1120], .cut 6 [133, 2150, 1120]] (by decide +kernel)

def nodeState424 : Position := ([0xc0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound424 : excluded 0xffffffffcccccccc target 6 nodeState424 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x29c8742dc8232dc1c78231c78632dc8662dcc668261c7bab1c78238660970970dc7977972dc1c73c71c71cf4dc7977974dc7974dc4dc7972dc9179174e41d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group422_2States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState422)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group422_2 : verifiedNodes 0xffffffffcccccccc target 6 group422_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1121]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound422 : excluded 0xffffffffcccccccc target 7 nodeState422 :=
  joinSelected (ps := (group422_0States ++ ([nodeState423] ++ (group422_1States ++ ([nodeState424] ++ (group422_2States ++ [])))))) (codes := (readCodes 183 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823497bab9274974dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc0008668662dcc762dc2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c7d17926d17d171c71c70e4926d180a30000a3d17823d17d17000d170a38230a3d17000d170a38660a30a3000c17d17866c172ab797797d17ba7d17d177977972abba72a3d172dcd170a3a7a0a30a32dc917d17a7a917000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group422_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState423] from ⟨nodeBound423, True.intro⟩) (verified_append group422_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState424] from ⟨nodeBound424, True.intro⟩) (verified_append group422_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState425 : Position := ([0xc0c0, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group425_0States : List Position := (readCodes 3 0x162361360).map (stepNumber 0xffffffffcccccccc nodeState425)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group425_0 : verifiedNodes 0xffffffffcccccccc target 6 group425_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69], .cut 1 [2117, 160], .cut 1 [2117, 160, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound425 : excluded 0xffffffffcccccccc target 7 nodeState425 :=
  joinSelected (ps := (group425_0States ++ [])) (codes := (readCodes 64 0x1c769c1c769c69c1c769c1c78238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c729c1c72dc2dc8338232dc8662dc2dcc660dc797ba77971c70a31c70e30a38230000a70a38667970a37972a32dc0a32dc4a31c769c1c769c000000)) (by decide) (by decide) (by decide +kernel) (verified_append group425_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group402_3States : List Position := (readCodes 1 0x961).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_3 : verifiedNodes 0xffffffffcccccccc target 7 group402_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 128]] (by decide +kernel)

def nodeState426 : Position := ([0xc0c0, 0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1077952576, 3233857728, 6148914690950186052, 0)

end Rowsffffffffcccccccch11

end SixInput128114
