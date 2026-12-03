import RowSlice0266

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState204 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group204_0States : List Position := (readCodes 4 0x162361360160).map (stepNumber 0xffffffffcccccccc nodeState204)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group204_0 : verifiedNodes 0xffffffffcccccccc target 6 group204_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 1088], .cut 13 [69], .cut 1 [133], .cut 1 [133, 2150, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound204 : excluded 0xffffffffcccccccc target 7 nodeState204 :=
  joinSelected (ps := (group204_0States ++ [])) (codes := (readCodes 66 0x1c769c1c769c69c1c769c1c78238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c769c1c769c823833823c23866fab866c66ba7797ba77971c79261c79264b38230004b74b3866797ba7797ba74b3a7a4a31c769c1c769c000000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group204_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group200_2States : List Position := (readCodes 7 0xb52752b71a71971871961).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_2 : verifiedNodes 0xffffffffcccccccc target 7 group200_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 2117], .cut 62 [133], .cut 27 [133], .cut 27 [133], .cut 18 [133], .cut 12 [133], .cut 12 [133]] (by decide +kernel)

def nodeState205 : Position := ([0xcccc, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group205_0States : List Position := (readCodes 5 0xb51751351b50750).map (stepNumber 0xffffffffcccccccc nodeState205)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group205_0 : verifiedNodes 0xffffffffcccccccc target 6 group205_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117], .cut 16 [2084, 2181], .cut 16 [100, 69], .cut 12 [133], .cut 16 [100, 69]] (by decide +kernel)

def nodeState206 : Position := ([0xcccc, 0xc0c0c0c0, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group206_0States : List Position := (readCodes 1 0x331).map (stepNumber 0xffffffffcccccccc nodeState206)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group206_0 : verifiedNodes 0xffffffffcccccccc target 5 group206_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [3170, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound206 : excluded 0xffffffffcccccccc target 6 nodeState206 :=
  joinSelected (ps := (group206_0States ++ [])) (codes := (readCodes 42 0x1c74a31c74e369c1c769c1c74a34e64a39231c769c1c769c4a3a5ca5c6ab4e6a5ca5cbbb1c73c71c71cf4a34ab4a3a23ba3ba34e6a66797000917917a5c78f)) (by decide) (by decide) (by decide +kernel) (verified_append group206_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group205_1States : List Position := (readCodes 5 0xb52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState205)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group205_1 : verifiedNodes 0xffffffffcccccccc target 6 group205_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 2150, 1127], .cut 6 [133, 2150, 1127], .cut 6 [133, 2150, 1127], .cut 19 [133, 2150, 1127], .cut 29 [129, 2146]] (by decide +kernel)

def nodeState207 : Position := ([0xcccc, 0xc0c0c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group207_0States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffcccccccc nodeState207)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group207_0 : verifiedNodes 0xffffffffcccccccc target 5 group207_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1061, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound207 : excluded 0xffffffffcccccccc target 6 nodeState207 :=
  joinSelected (ps := (group207_0States ++ [])) (codes := (readCodes 42 0x69ca5c4a3a5c4e41c74a31c7863a5c866a5c4e64a61c7bab1c74a38664a39234dc7977974dc1c73c71c71cf4a37977976a37974dc4dc797000917917a5c1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group207_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group205_2States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState205)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group205_2 : verifiedNodes 0xffffffffcccccccc target 6 group205_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 2150, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound205 : excluded 0xffffffffcccccccc target 7 nodeState205 :=
  joinSelected (ps := (group205_0States ++ ([nodeState206] ++ (group205_1States ++ ([nodeState207] ++ (group205_2States ++ [])))))) (codes := (readCodes 126 0x8641c71c7823bb08238231c71c7864bb086386669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cfba7823823797a2b797797823797ba7a2ba237978667974dcbab4dc4dc8664dc797bab797a5c1c71c700069c69c0001c71c7a5c69c69c000823823a5c4b3a5ca5c823a5c0004b34a3000866866a5c4f6a5ca5c866a5c0004f64e6a5cba785c000797797000ba7ba7a5c7977970000000000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group205_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState206] from ⟨nodeBound206, True.intro⟩) (verified_append group205_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState207] from ⟨nodeBound207, True.intro⟩) (verified_append group205_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState208 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group208_0States : List Position := (readCodes 2 0x361360).map (stepNumber 0xffffffffcccccccc nodeState208)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group208_0 : verifiedNodes 0xffffffffcccccccc target 6 group208_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 2181], .cut 16 [100, 69]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound208 : excluded 0xffffffffcccccccc target 7 nodeState208 :=
  joinSelected (ps := (group208_0States ++ [])) (codes := (readCodes 47 0x1c78231c786369c1c769c1c78238668239231c73c71c71cf823797797a237974dc4dc7971c769c1c769c823833823c23866fab866c66ba7797ba77971c79261c7e1c4b3000000)) (by decide) (by decide) (by decide +kernel) (verified_append group208_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group200_3States : List Position := (readCodes 1 0x962).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_3 : verifiedNodes 0xffffffffcccccccc target 7 group200_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 2117]] (by decide +kernel)

def nodeState209 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group209_0States : List Position := (readCodes 2 0x341141).map (stepNumber 0xffffffffcccccccc nodeState209)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group209_0 : verifiedNodes 0xffffffffcccccccc target 6 group209_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [133, 1157], .cut 70 [3170]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound209 : excluded 0xffffffffcccccccc target 7 nodeState209 :=
  joinSelected (ps := (group209_0States ++ [])) (codes := (readCodes 46 0x8241c78231c769c1c769c1c78238668239231c769c1c769c823a7a823e2b866fab866bbb1c73c71c71cf82382b823a23ba3ba3866a667976bb4a34a36ab000a7a000a7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group209_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group200_4States : List Position := (readCodes 5 0xb63863b53853a43).map (stepNumber 0xffffffffcccccccc nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_4 : verifiedNodes 0xffffffffcccccccc target 7 group200_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 2150], .cut 6 [133, 2150], .cut 6 [133, 2150], .cut 48 [133, 2150], .cut 48 [133, 2150]] (by decide +kernel)

def nodeState210 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group210_0States : List Position := (readCodes 2 0x371171).map (stepNumber 0xffffffffcccccccc nodeState210)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group210_0 : verifiedNodes 0xffffffffcccccccc target 6 group210_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 3109], .cut 70 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound210 : excluded 0xffffffffcccccccc target 7 nodeState210 :=
  joinSelected (ps := (group210_0States ++ [])) (codes := (readCodes 46 0x69c874823823c648241c78231c7876866866c668261c7bab1c78238668239234dc7977974dc1c73c71c71cf79782b8237977974dc4dc7974f44a34a34e4000a7a000a7a1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group210_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
