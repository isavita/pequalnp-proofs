import RowSlice0265

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound74 : excluded 0xffffffffcccccccc target 8 nodeState74 :=
  joinSelected (ps := (group74_0States ++ ([nodeState75] ++ ([nodeState78] ++ (group74_1States ++ ([nodeState81] ++ (group74_2States ++ ([nodeState85] ++ (group74_3States ++ ([nodeState105] ++ (group74_4States ++ ([nodeState122] ++ (group74_5States ++ ([nodeState125] ++ (group74_6States ++ ([nodeState128] ++ (group74_7States ++ ([nodeState135] ++ (group74_8States ++ ([nodeState139] ++ (group74_9States ++ ([nodeState145] ++ (group74_10States ++ ([nodeState152] ++ ([nodeState161] ++ ([nodeState165] ++ (group74_11States ++ ([nodeState172] ++ ([nodeState178] ++ ([nodeState186] ++ ([nodeState188] ++ ([nodeState194] ++ [])))))))))))))))))))))))))))))))) (codes := (readCodes 240 0x8641c71c700082369c69c0008231c71c700086469c69c0004d869c4980000871c708700008769c0870004d81c70c70004978234970000879270870000878230870004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f287000a7a1c71c700000069c69c0000001c71c7000a7a69c69c00000082378f000a7ac3378f000a7a823823000000c33c23000000087087000a7a497497000a7a087087000000497497000a7aba7ba7000000797797000000ba7ba7000a7a7977970001e61c71c70009079269070009071c71c70001e6926fa00004b3000b8f0009078239070009070009070004b3823d170009070870870004b38660e60004b3087087000907866807000b0f797b07000907ba7907000907797907000b0fba790f0004b3000d07000907a7a9070009070009070004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group74_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState75] from ⟨nodeBound75, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState78] from ⟨nodeBound78, True.intro⟩) (verified_append group74_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState81] from ⟨nodeBound81, True.intro⟩) (verified_append group74_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState85] from ⟨nodeBound85, True.intro⟩) (verified_append group74_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState105] from ⟨nodeBound105, True.intro⟩) (verified_append group74_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState122] from ⟨nodeBound122, True.intro⟩) (verified_append group74_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState125] from ⟨nodeBound125, True.intro⟩) (verified_append group74_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState128] from ⟨nodeBound128, True.intro⟩) (verified_append group74_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState135] from ⟨nodeBound135, True.intro⟩) (verified_append group74_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState139] from ⟨nodeBound139, True.intro⟩) (verified_append group74_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState145] from ⟨nodeBound145, True.intro⟩) (verified_append group74_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState152] from ⟨nodeBound152, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState161] from ⟨nodeBound161, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState165] from ⟨nodeBound165, True.intro⟩) (verified_append group74_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState172] from ⟨nodeBound172, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState178] from ⟨nodeBound178, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState186] from ⟨nodeBound186, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState188] from ⟨nodeBound188, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState194] from ⟨nodeBound194, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))))))))))))))))))))

def group1_2States : List Position := (readCodes 25 0xd41c41841f31e31d31c31f21721e21a21d21921521f60b60e60a60d60960c60860d50950550).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffffffcccccccc target 8 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 16 [100], .cut 16 [100], .cut 33 [], .cut 33 [133], .cut 15 [], .cut 5 [], .cut 15 [], .cut 15 [133], .cut 33 [], .cut 5 [], .cut 7 [3236], .cut 7 [3236], .cut 7 [3236], .cut 0 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 8 [133], .cut 9 [133], .cut 10 [], .cut 11 [133], .cut 12 [133], .cut 12 [133], .cut 67 []] (by decide +kernel)

def nodeState200 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group200_0States : List Position := (readCodes 25 0x941841b31731331a31931531131831b21721321b10710310a10610210910510110810410010).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_0 : verifiedNodes 0xffffffffcccccccc target 7 group200_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133], .cut 6 [133], .cut 6 [133, 2150], .cut 6 [2117], .cut 6 [133, 2150], .cut 6 [2117], .cut 6 [], .cut 6 [133], .cut 6 [2117], .cut 12 [2181], .cut 13 [133], .cut 12 [2181], .cut 1 [133, 102], .cut 12 [133], .cut 1 [133, 102], .cut 6 [133], .cut 13 [133], .cut 0 [2117], .cut 13 [133], .cut 13 [133], .cut 6 [133, 3238], .cut 14 [2117], .cut 6 [133, 3238], .cut 8 [133], .cut 68 [133]] (by decide +kernel)

def group200_1States : List Position := (readCodes 4 0x951551b41a41).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_1 : verifiedNodes 0xffffffffcccccccc target 7 group200_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [133], .cut 8 [133], .cut 65 [133], .cut 1 [133, 1126]] (by decide +kernel)

def nodeState201 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group201_0States : List Position := (readCodes 16 0x751551741541721a21921521b50750350a50950550150850).map (stepNumber 0xffffffffcccccccc nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_0 : verifiedNodes 0xffffffffcccccccc target 6 group201_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [2117, 1088], .cut 13 [], .cut 13 [133], .cut 13 [69, 1088], .cut 7 [3236, 2150, 1120], .cut 7 [3236, 2150, 1120], .cut 0 [2117, 1088], .cut 2 [2117, 1088], .cut 65 [133, 1091], .cut 12 [133, 1094], .cut 1 [133, 1094], .cut 1 [133]] (by decide +kernel)

def nodeState202 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound202 : excluded 0xffffffffcccccccc target 6 nodeState202 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x1c769c1c769c69c1c769c1c78238660870871c769c1c769c823a7a823e2b866fab866bbb1c73c71c71cf82382b823a23ba3ba3866a667976bb9179176ab78f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group201_1States : List Position := (readCodes 5 0xb52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_1 : verifiedNodes 0xffffffffcccccccc target 6 group201_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 2150, 1120], .cut 6 [133, 2150, 1120], .cut 6 [133, 2150, 1120], .cut 70 [1058], .cut 61 [3109]] (by decide +kernel)

def nodeState203 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound203 : excluded 0xffffffffcccccccc target 6 nodeState203 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x69c874823823c641c78231c7863876866866c668261c7bab1c78238660870874dc7977974dc1c73c71c71cf4dc7977974dc7974dc4dc7974f49179174e41d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group201_2States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_2 : verifiedNodes 0xffffffffcccccccc target 6 group201_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound201 : excluded 0xffffffffcccccccc target 7 nodeState201 :=
  joinSelected (ps := (group201_0States ++ ([nodeState202] ++ (group201_1States ++ ([nodeState203] ++ (group201_2States ++ [])))))) (codes := (readCodes 189 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab9270874dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab797a7a1c71c700069c69c0001c71c7a7a69c69c000823823a7ac33833a7a823823000c33c23000866866a7ac76faba7a866866000c76c66a7aba7ba7000797797000ba7ba7a7a7977974f41c71c7d17926d17d171c71c74f4926d184b30004b3d17823d17d17000d174b3823823d17000d174b38668664b3000c17d17866c176bb797797d17ba7d17d177977976bbba7ba7d17000d17000a7aa7a000000917000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group201_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState202] from ⟨nodeBound202, True.intro⟩) (verified_append group201_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState203] from ⟨nodeBound203, True.intro⟩) (verified_append group201_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
