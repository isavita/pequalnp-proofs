import RowSlice0291

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group318_5States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_5 : verifiedNodes 0xffffffffcccccccc target 8 group318_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2149], .cut 66 [2149], .cut 64 [2149], .cut 64 [2149]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound318 : excluded 0xffffffffcccccccc target 9 nodeState318 :=
  joinSelected (ps := (group318_0States ++ ([nodeState319] ++ (group318_1States ++ ([nodeState327] ++ (group318_2States ++ ([nodeState347] ++ (group318_3States ++ (group318_4States ++ ([nodeState349] ++ (group318_5States ++ []))))))))))) (codes := (readCodes 260 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c7000087823087000866927866000866823823000087927087000c7a1c71c7000ba73cf3cf000ba71c71c7000c7a3cf3cf000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7087087000c7a28f28f000c7a087087000ba728f28f0001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba778f0001d8fb71d80001d8ba71d800078ffb778f0000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e80870870000a38660a30000a30870870001e88661e4000000000b870000003cf3cf0000001c71c70000003cf3cf0000001c71c700000000000000000028f28f00000008708700000028f28f00000008708700000000079700000078f78f0000001d81d800000078f78f0000001d81d8000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group318_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState319] from ⟨nodeBound319, True.intro⟩) (verified_append group318_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState327] from ⟨nodeBound327, True.intro⟩) (verified_append group318_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState347] from ⟨nodeBound347, True.intro⟩) (verified_append group318_3 (verified_append group318_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState349] from ⟨nodeBound349, True.intro⟩) (verified_append group318_5 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))

def group0_1States : List Position := (readCodes 2 0xc30f20).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffffcccccccc target 9 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 12 []] (by decide +kernel)

def nodeState351 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444], 1085102595754478796, 3435973836, 1085102592520621068, 1)

def group351_0States : List Position := (readCodes 7 0xf40b40740f30b30e30630).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_0 : verifiedNodes 0xffffffffcccccccc target 8 group351_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 65 [], .cut 71 [], .cut 71 [], .cut 1 [3141], .cut 71 [], .cut 71 []] (by decide +kernel)

def nodeState352 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group352_0States : List Position := (readCodes 1 0xc10).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_0 : verifiedNodes 0xffffffffcccccccc target 7 group352_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1093, 1094]] (by decide +kernel)

def nodeState353 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group353_0States : List Position := (readCodes 14 0xb21721a60960b50850b40840a30930b20720b10610).map (stepNumber 0xffffffffcccccccc nodeState353)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group353_0 : verifiedNodes 0xffffffffcccccccc target 6 group353_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1124, 1126, 1127], .cut 3 [1124, 1126, 1127], .cut 1 [3172, 1126, 1127], .cut 3 [1124, 1126, 1127], .cut 13 [1124, 3174, 1127], .cut 6 [1124, 1126, 1127], .cut 65 [1124, 1094], .cut 65 [1124, 1094], .cut 67 [1124, 1094], .cut 20 [2148, 1094], .cut 45 [1093, 1094], .cut 15 [1124, 1126, 1127], .cut 1 [2148, 1126, 1127], .cut 3 [1124, 1126, 1127]] (by decide +kernel)

def nodeState354 : Position := ([0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group354_0States : List Position := (readCodes 3 0x254041031).map (stepNumber 0xffffffffcccccccc nodeState354)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group354_0 : verifiedNodes 0xffffffffcccccccc target 5 group354_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 39 [1124, 1094], .cut 6 [1093, 1094], .cut 9 [2179, 1094, 1159]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound354 : excluded 0xffffffffcccccccc target 6 nodeState354 :=
  joinSelected (ps := (group354_0States ++ [])) (codes := (readCodes 58 0x1c70a31c70e31c73c71c71cf0a30000a3b271c79071c7d18b8f907907927b0790790790f4980870870c70a30870871e408f0e61c749c1c74dc0a34dc4dc6b37977974dc0009074dc9070000874dc087697ba71d81d83d8)) (by decide) (by decide) (by decide +kernel) (verified_append group354_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group353_1States : List Position := (readCodes 15 0xb32a32632232932832432032b61861a51951a41941a31).map (stepNumber 0xffffffffcccccccc nodeState353)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group353_1 : verifiedNodes 0xffffffffcccccccc target 6 group353_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 1126, 1127], .cut 9 [2179, 1126, 1127], .cut 8 [1124, 1126, 1127], .cut 9 [2179, 1126, 1127], .cut 8 [1124, 1126, 1127], .cut 41 [1124, 1126, 1127], .cut 135 [1124, 1094], .cut 6 [67, 1126, 1127], .cut 43 [1093, 1094], .cut 6 [67, 1126, 1127], .cut 13 [3141, 1094], .cut 13 [3141, 1094], .cut 43 [1093, 1094], .cut 13 [3141, 1094], .cut 6 [3139, 1126, 1127]] (by decide +kernel)

def nodeState355 : Position := ([0xffff0000cccc, 0xf0f0f00cccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 4238681763007692, 72057589756382412, 1085102595754478796, 0)

def group355_0States : List Position := (readCodes 8 0xb41841a31931721521b10810).map (stepNumber 0xffffffffcccccccc nodeState355)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group355_0 : verifiedNodes 0xffffffffcccccccc target 5 group355_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 75 [1093, 5, 1127], .cut 50 [1124, 1126, 1, 1160], .cut 4 [1093, 4, 1127], .cut 8 [1124, 1126, 1, 1160], .cut 13 [3141, 1094], .cut 13 [69, 1094], .cut 151 [133, 1094], .cut 32 [2148, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound355 : excluded 0xffffffffcccccccc target 6 nodeState355 :=
  joinSelected (ps := (group355_0States ++ [])) (codes := (readCodes 96 0xe41c71c70a3bb00a30a31c71c70e4bb0fa04d869c4980871c708708769c0874d81c70c7fbb0a30a30879270870870a3087fbb9271e41e61c71c790769c9079071c71c71e669cd180000a3b8f9079279079070a3907000927927907087087000fbb0e6000087087907fbb907b0f000b07907ba7907907000907b0fba790f0009079071d8d17d071d8907907000d17917)) (by decide) (by decide) (by decide +kernel) (verified_append group355_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group353_2States : List Position := (readCodes 13 0x962862b52a52952852b42a42642242942842442).map (stepNumber 0xffffffffcccccccc nodeState353)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group353_2 : verifiedNodes 0xffffffffcccccccc target 6 group353_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [1093, 1094], .cut 65 [1124, 1094], .cut 7 [1093, 1094], .cut 53 [3205, 1094], .cut 65 [1124, 1094], .cut 7 [1093, 1094], .cut 65 [1124, 1094], .cut 29 [1124, 1122], .cut 7 [1093, 1094], .cut 7 [1061, 1126], .cut 143 [2179, 1094], .cut 34 [1093, 1094], .cut 45 [1093, 1094]] (by decide +kernel)

def nodeState356 : Position := ([0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group356_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xffffffffcccccccc nodeState356)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group356_0 : verifiedNodes 0xffffffffcccccccc target 5 group356_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound356 : excluded 0xffffffffcccccccc target 6 nodeState356 :=
  joinSelected (ps := (group356_0States ++ [])) (codes := (readCodes 42 0x69c0a369c0e469c907907f20b8f9079079274d80870874d80a30870871e40e61c70e40a30e40a31e69071e69074d80874d80874dc79700079778f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append group356_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group353_3States : List Position := (readCodes 7 0xb54854b53853b43743b62).map (stepNumber 0xffffffffcccccccc nodeState353)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group353_3 : verifiedNodes 0xffffffffcccccccc target 6 group353_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1093, 1094], .cut 1 [2117, 1157, 1127], .cut 65 [1124, 1094], .cut 29 [1124, 1122], .cut 65 [1124, 1094], .cut 24 [1124, 1094], .cut 1 [1124, 2146, 1127]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
