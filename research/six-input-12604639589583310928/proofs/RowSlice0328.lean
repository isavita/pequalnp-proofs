import RowSlice0327

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound563 : excluded 0xffffffffcccccccc target 5 nodeState563 :=
  joinSelected (ps := (group563_0States ++ [])) (codes := (readCodes 54 0xd18d171c71c749849869c4d84974974d8d17d18797797f187974dcd177977974dc4d8797918918926d189179172dcd170d80d82dc4d80dc797b977971e6b8fb8fd18b8fd17907907000b87b871e6b8f78f)) (by decide) (by decide) (by decide +kernel) (verified_append group563_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group562_0States : List Position := (readCodes 7 0x750550740540930530b10).map (stepNumber 0xffffffffcccccccc nodeState562)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group562_0 : verifiedNodes 0xffffffffcccccccc target 5 group562_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [2, 1094, 3073], .cut 65 [2, 1094, 3073], .cut 65 [2, 1094, 3073], .cut 1 [2117, 1094], .cut 16 [2084, 69], .cut 27 [2117, 1094, 3073], .cut 18 [2117, 1094, 3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound562 : excluded 0xffffffffcccccccc target 6 nodeState562 :=
  joinSelected (ps := ([nodeState563] ++ (group562_0States ++ []))) (codes := (readCodes 171 0xe469c69c0a3bb00a30a369c1c70e4bb01c70e669c69cbab9260a6bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dc7970a37974dc2ab4dc4dc0a34dc7972ab7977970e67974dcbab4dc4dc0e64dc797bab7971d89261d878f69c78f78f92678f1d869c1d878f0a378f1d84b31d81d80a31d878f4b378f78f0e678f2dc4f62dc2dc0e62dc78f4f678f78fba77871d87977871d8ba71d878f79778f1e60001e6b8f69cb8fb8f000b8f1e669cd18b8f000b8f1e60a30a31e6000907b8f0a39070000004d8b8f797b871e64dcb871e6797797b8f4dcb8f00078f78fb8f2dcb8fb8f78f78f0002dc2dc)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState563] from ⟨nodeBound563, True.intro⟩) (verified_append group562_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group561_0States : List Position := (readCodes 6 0xb52852b51751b50750).map (stepNumber 0xffffffffcccccccc nodeState561)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group561_0 : verifiedNodes 0xffffffffcccccccc target 6 group561_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117, 1094], .cut 29 [2113, 32], .cut 12 [5], .cut 12 [5, 1094], .cut 29 [2113, 32], .cut 29 [2113, 32]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound561 : excluded 0xffffffffcccccccc target 7 nodeState561 :=
  joinSelected (ps := ([nodeState562] ++ (group561_0States ++ []))) (codes := (readCodes 126 0xe469c69c0a3bb00a30a369c69c0e4bb00e30e669c69cbab9260a6bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dcba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7971d89261d878f69c78f78f92678f1d869c1d80000a30a378f4b378f78f0a378f0004b34a378f0e678f2dc4f62dc2dc0e62dc78f4f678f78fba77871d87977871d8ba71d878f79778f0000001e8000000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState562] from ⟨nodeBound562, True.intro⟩) (verified_append group561_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def nodeState564 : Position := ([0x40404040, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def nodeState565 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 1077952576, 3689348817318890700, 3)

def group565_0States : List Position := (readCodes 6 0x151141360160350150).map (stepNumber 0xffffffffcccccccc nodeState565)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group565_0 : verifiedNodes 0xffffffffcccccccc target 5 group565_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061], .cut 16 [36], .cut 27 [2117, 1094, 3073], .cut 18 [1061, 3073], .cut 65 [2, 1094, 3073], .cut 1 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound565 : excluded 0xffffffffcccccccc target 6 nodeState565 :=
  joinSelected (ps := (group565_0States ++ [])) (codes := (readCodes 77 0x69c8231c71c769c82669c86682386682392349c7977974dc7974dc4dc7977974dc4dc7971d878f78f1d878f1d81d878f78f2dc2dc78f7877871d878f69c92669ce1c0a30a30008230e6000866797ba7797c5c78f2fa78fa5c00069c00069c0008230008234d87974dc7974dc78f2dc78f2dcb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group565_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group564_0States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffcccccccc nodeState564)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group564_0 : verifiedNodes 0xffffffffcccccccc target 6 group564_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound564 : excluded 0xffffffffcccccccc target 7 nodeState564 :=
  joinSelected (ps := ([nodeState565] ++ (group564_0States ++ []))) (codes := (readCodes 47 0x69c82369c86369c82669c86682386682392349c7977974dc823797797a237974dc4dc7971d878f78f1d882378f78fc2378f2dc2dc78f7877871d878f69c92669ce1c0a3000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState565] from ⟨nodeBound565, True.intro⟩) (verified_append group564_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group549_3States : List Position := (readCodes 1 0x962).map (stepNumber 0xffffffffcccccccc nodeState549)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group549_3 : verifiedNodes 0xffffffffcccccccc target 7 group549_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 32]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound549 : excluded 0xffffffffcccccccc target 8 nodeState549 :=
  joinSelected (ps := (group549_0States ++ ([nodeState550] ++ (group549_1States ++ ([nodeState555] ++ ([nodeState558] ++ (group549_2States ++ ([nodeState561] ++ ([nodeState564] ++ (group549_3States ++ [])))))))))) (codes := (readCodes 216 0x86492682482369c69c82392682386469c69c86669c69cbab926826bab69c69c866926866bab823823866927866866823823bab9279234dc92649c79769c7977979267974dc69c4dc797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7971d89261d878f69c78f78f92678f1d869c1d878f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e469c69c0a39260a30a369c69c0e49260e30000000000000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a300000000000069c69c0000000000000001c70000000000000000000007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d8000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group549_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState550] from ⟨nodeBound550, True.intro⟩) (verified_append group549_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState555] from ⟨nodeBound555, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState558] from ⟨nodeBound558, True.intro⟩) (verified_append group549_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState561] from ⟨nodeBound561, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState564] from ⟨nodeBound564, True.intro⟩) (verified_append group549_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group401_5States : List Position := (readCodes 1 0x960).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_5 : verifiedNodes 0xffffffffcccccccc target 8 group401_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 []] (by decide +kernel)

def nodeState566 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group566_0States : List Position := (readCodes 11 0xb41741541841b70770370b60a60660260).map (stepNumber 0xffffffffcccccccc nodeState566)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group566_0 : verifiedNodes 0xffffffffcccccccc target 7 group566_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [2117], .cut 27 [], .cut 46 [2117], .cut 26 [3077], .cut 12 [3077], .cut 46 [2117], .cut 12 [1029], .cut 65 [1026], .cut 12 [1029], .cut 12 [1029]] (by decide +kernel)

def nodeState567 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55555555c4c4c4c4], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group567_0States : List Position := (readCodes 11 0x662562462761661561461b41841b40740).map (stepNumber 0xffffffffcccccccc nodeState567)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group567_0 : verifiedNodes 0xffffffffcccccccc target 6 group567_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1029], .cut 12 [1061, 1062], .cut 29 [2113, 1056], .cut 29 [2113, 1056], .cut 15 [2117, 1094], .cut 46 [2117, 1094], .cut 15 [2117, 1094], .cut 174 [2117, 1094], .cut 41 [2117, 1094], .cut 46 [2117, 1094], .cut 41 [2117, 1094]] (by decide +kernel)

def nodeState568 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x55005500c400c400, 0x5555555544444444], 6124988955000620032, 71777214291247308, 6148914693106091204, 3)

end Rowsffffffffcccccccch11

end SixInput128114
