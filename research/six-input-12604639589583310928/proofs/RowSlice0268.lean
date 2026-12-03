import RowSlice0267

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group200_5States : List Position := (readCodes 1 0xa73).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_5 : verifiedNodes 0xffffffffcccccccc target 7 group200_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 2150]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound200 : excluded 0xffffffffcccccccc target 8 nodeState200 :=
  joinSelected (ps := (group200_0States ++ (group200_1States ++ ([nodeState201] ++ ([nodeState204] ++ (group200_2States ++ ([nodeState205] ++ ([nodeState208] ++ (group200_3States ++ ([nodeState209] ++ (group200_4States ++ ([nodeState210] ++ (group200_5States ++ []))))))))))))) (codes := (readCodes 195 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab797a7a1c71c700069c69c0001c71c7a7a69c69c000823823a7ac33833a7a823823000c33c23000866866a7ac76faba7a866866000c76c66a7aba7ba7000797797000ba7ba7a7a7977974f41c71c74b39269264b31c71c74f49269260000000000000004b70001c71c700069c69c0001c71c700069c69c0000000000000000870007977970004dc4dc0007977970004dc4dc000000000000a7aa7a000000000000a7aa7a000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group200_0 (verified_append group200_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState201] from ⟨nodeBound201, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState204] from ⟨nodeBound204, True.intro⟩) (verified_append group200_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState205] from ⟨nodeBound205, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState208] from ⟨nodeBound208, True.intro⟩) (verified_append group200_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState209] from ⟨nodeBound209, True.intro⟩) (verified_append group200_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState210] from ⟨nodeBound210, True.intro⟩) (verified_append group200_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

def nodeState211 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group211_0States : List Position := (readCodes 4 0xc21d30930530).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_0 : verifiedNodes 0xffffffffcccccccc target 7 group211_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093], .cut 71 [3236], .cut 71 [3236], .cut 3 [133, 3174]] (by decide +kernel)

def nodeState212 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group212_0States : List Position := (readCodes 6 0xa31931b21721b20720).map (stepNumber 0xffffffffcccccccc nodeState212)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group212_0 : verifiedNodes 0xffffffffcccccccc target 6 group212_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3172, 3174], .cut 75 [3205, 3174], .cut 1 [133, 2181, 3207], .cut 3 [133, 1157, 3207], .cut 71 [3236, 2181], .cut 8 [133, 1157, 3207]] (by decide +kernel)

def nodeState213 : Position := ([0xcccc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group213_0States : List Position := (readCodes 2 0x342041).map (stepNumber 0xffffffffcccccccc nodeState213)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group213_0 : verifiedNodes 0xffffffffcccccccc target 5 group213_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3174], .cut 8 [133, 102, 1190]] (by decide +kernel)

def nodeState214 : Position := ([0xcccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound214 : excluded 0xffffffffcccccccc target 5 nodeState214 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c73c71c71cf08708f0879179178234a391779779791787a9079071d890f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound213 : excluded 0xffffffffcccccccc target 6 nodeState213 :=
  joinSelected (ps := (group213_0States ++ ([nodeState214] ++ []))) (codes := (readCodes 55 0x9181c79171c71c73c71c71cf917000917b174980870870c708791782308708f4e31c74a31c74a39178239170008661c749c1c74dc91787a9174dc797797b970000874dc0876974dc6a34a34dcb87b871d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group213_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState214] from ⟨nodeBound214, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group212_1States : List Position := (readCodes 15 0x962b52852b42642842442042b32832b61861a51951a41).map (stepNumber 0xffffffffcccccccc nodeState212)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group212_1 : verifiedNodes 0xffffffffcccccccc target 6 group212_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1157, 3207], .cut 1 [133, 1157, 3207], .cut 40 [133, 1157, 3207], .cut 41 [133, 1157, 3207], .cut 42 [133, 3174], .cut 53 [133, 3174], .cut 53 [133, 3174], .cut 6 [133, 100, 3207], .cut 43 [3236, 3174], .cut 6 [133, 100, 3207], .cut 43 [3236, 3174], .cut 6 [133, 3172, 3207], .cut 1 [133, 3174], .cut 1 [133, 3174], .cut 45 [133, 3174]] (by decide +kernel)

def nodeState215 : Position := ([0xcccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group215_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xffffffffcccccccc nodeState215)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group215_0 : verifiedNodes 0xffffffffcccccccc target 5 group215_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound215 : excluded 0xffffffffcccccccc target 6 nodeState215 :=
  joinSelected (ps := (group215_0States ++ [])) (codes := (readCodes 42 0xb2091791769c4d80870874d80879178230874e469c4a369c4a39178239178661c78649178649174d80874d80874e44a34e44a34dc79700079778f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append group215_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group212_2States : List Position := (readCodes 6 0xa54954a53953b43743).map (stepNumber 0xffffffffcccccccc nodeState212)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group212_2 : verifiedNodes 0xffffffffcccccccc target 6 group212_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1157], .cut 1 [133, 102, 1190], .cut 24 [133, 1157, 3207], .cut 25 [133, 1157, 3207], .cut 24 [133, 1157, 3207], .cut 25 [133, 1157, 3207]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound212 : excluded 0xffffffffcccccccc target 7 nodeState212 :=
  joinSelected (ps := (group212_0States ++ ([nodeState213] ++ (group212_1States ++ ([nodeState215] ++ (group212_2States ++ [])))))) (codes := (readCodes 165 0x8649269189171c71c79179269178641c71c74d869c4980871c708708769c0874d81c70c70878230870009179170008238230879170874e4e3a4e34a31c71c74a3e3a4a34e41c71c74a38234a30009179170008238234a3917917000000866a7a1c71c700069c69c0001c71c7a7a69c69c000917917a7ae3ba7aa7a917917000e3be2b000087087a7a000a7aa7a0870870000000000004a34a3a7a6bb6aba7a4a34a30006bb6bb0001c71c7b973cf3c7b971c71c70003cf1cfb97917917000a2b82b000917917b97a2bb17b9708708700028f08f000087087b9728f287b974a3b970006bb6bb0004a34a3b976bbb9700000079700000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group212_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState213] from ⟨nodeBound213, True.intro⟩) (verified_append group212_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState215] from ⟨nodeBound215, True.intro⟩) (verified_append group212_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group211_1States : List Position := (readCodes 25 0xc61f51b51e51d51c51851f41b41e41d41c41841f31b31731e31d31531c31831f21e21a21d21).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_1 : verifiedNodes 0xffffffffcccccccc target 7 group211_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [3140], .cut 3 [133, 3174], .cut 3 [133, 3174], .cut 3 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 7 [3236], .cut 71 [3236], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 13 [133, 1126], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 48 [133, 3174], .cut 48 [133, 3174], .cut 48 [133, 3174], .cut 19 [133, 3174], .cut 48 [133, 3174], .cut 48 [133, 3174], .cut 33 [133, 3174]] (by decide +kernel)

def nodeState216 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

end Rowsffffffffcccccccch11

end SixInput128114
