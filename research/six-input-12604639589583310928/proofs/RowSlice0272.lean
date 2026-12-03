import RowSlice0271

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState235 : Position := ([0xcccc, 0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group235_0States : List Position := (readCodes 8 0x372361331131310210110010).map (stepNumber 0xffffffffcccccccc nodeState235)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group235_0 : verifiedNodes 0xffffffffcccccccc target 6 group235_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5, 1094], .cut 34 [133, 1094], .cut 36 [128, 1094], .cut 7 [4, 1094], .cut 34 [133, 1094], .cut 2 [2052, 1094], .cut 16 [100, 2085], .cut 72 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound235 : excluded 0xffffffffcccccccc target 7 nodeState235 :=
  joinSelected (ps := (group235_0States ++ [])) (codes := (readCodes 62 0x8248238238634d80870874d88230870879234dc7977974dc823797797a2308708f087287926936926d26823833823c23087497087497ba7797ba7797000926d181c70000874d80874d87974dc7974dc000a7a000a7ad17000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group235_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group230_1States : List Position := (readCodes 5 0xc32f61b61e61d61).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_1 : verifiedNodes 0xffffffffcccccccc target 7 group230_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1094], .cut 37 [1061], .cut 74 [1061], .cut 74 [1061], .cut 3 [133, 1094]] (by decide +kernel)

def nodeState236 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group236_0States : List Position := (readCodes 9 0xb32732b31731331531831b30730).map (stepNumber 0xffffffffcccccccc nodeState236)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group236_0 : verifiedNodes 0xffffffffcccccccc target 6 group236_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3172, 1094], .cut 75 [3205, 1094], .cut 75 [133, 1094], .cut 7 [3236, 1094], .cut 7 [3236, 1094], .cut 7 [3236, 1094], .cut 76 [1124, 1094], .cut 1 [133, 2181, 1127], .cut 3 [133, 1157, 1127]] (by decide +kernel)

def nodeState237 : Position := ([0xcccc, 0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group237_0States : List Position := (readCodes 3 0x254042340).map (stepNumber 0xffffffffcccccccc nodeState237)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group237_0 : verifiedNodes 0xffffffffcccccccc target 5 group237_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 78 [1124, 1094], .cut 6 [133, 1094], .cut 9 [133, 2212, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound237 : excluded 0xffffffffcccccccc target 6 nodeState237 :=
  joinSelected (ps := (group237_0States ++ [])) (codes := (readCodes 45 0x1c78231c78631c73c71c71cf823000823b274980870870c782308708792308f1c749c1c74dc8234dc4dce237977974dc0000874dc087697b17917917ba70001d81d83d8)) (by decide) (by decide) (by decide +kernel) (verified_append group237_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group236_1States : List Position := (readCodes 10 0x963b53853b43843b62862a52952a42).map (stepNumber 0xffffffffcccccccc nodeState236)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group236_1 : verifiedNodes 0xffffffffcccccccc target 6 group236_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1157, 1127], .cut 9 [133, 2212, 1127], .cut 8 [133, 1157, 1127], .cut 41 [133, 1157, 1127], .cut 42 [133, 1094], .cut 6 [133, 100, 1127], .cut 6 [133, 3172, 1127], .cut 123 [133, 1094], .cut 82 [3109], .cut 45 [133, 1094]] (by decide +kernel)

def nodeState238 : Position := ([0xcccc, 0xcccccccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group238_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState238)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group238_0 : verifiedNodes 0xffffffffcccccccc target 5 group238_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound238 : excluded 0xffffffffcccccccc target 6 nodeState238 :=
  joinSelected (ps := (group238_0States ++ [])) (codes := (readCodes 33 0x69c82369c8644d80870874d88230870879231c78648238648234d80874d80874dc797000797917a7aa5c91778f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append group238_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound236 : excluded 0xffffffffcccccccc target 7 nodeState236 :=
  joinSelected (ps := (group236_0States ++ ([nodeState237] ++ (group236_1States ++ ([nodeState238] ++ []))))) (codes := (readCodes 126 0x8641c71c7823bb08238231c71c7864bb08634d869c4980871c708708769c0874d81c70c7bab823823087927087087823087bab927923a7a1c71c700069c69c0001c71c7a7a69c69c000823823a7ae3ba7aa7a823823000e3be2b000087087a7afbbfaba7a087087000fbbbbb0001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f287000000797000000000917a7a917917000917000a7aa5c00000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group236_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState237] from ⟨nodeBound237, True.intro⟩) (verified_append group236_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState238] from ⟨nodeBound238, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group230_2States : List Position := (readCodes 17 0xc62f52b52e52d52c52852f42b42e42d42c42842f32e32a32d32).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_2 : verifiedNodes 0xffffffffcccccccc target 7 group230_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1060], .cut 3 [133, 1094], .cut 3 [133, 1094], .cut 3 [133, 1094], .cut 6 [133, 1094], .cut 6 [133, 1094], .cut 13 [133, 1094], .cut 6 [133, 1094], .cut 6 [133, 1094], .cut 6 [133, 1094], .cut 19 [133, 1094], .cut 19 [133, 1094], .cut 7 [3236, 1094], .cut 2 [1061], .cut 29 [129], .cut 29 [129], .cut 33 [133, 1094]] (by decide +kernel)

def nodeState239 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group239_0States : List Position := (readCodes 8 0x562b61761361561861b60760).map (stepNumber 0xffffffffcccccccc nodeState239)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group239_0 : verifiedNodes 0xffffffffcccccccc target 6 group239_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1061, 3109], .cut 34 [1061, 3238], .cut 34 [133, 1094], .cut 36 [133, 1094], .cut 36 [133, 1094], .cut 36 [133, 1094], .cut 74 [1061, 1061], .cut 45 [133, 1094]] (by decide +kernel)

def nodeState240 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound240 : excluded 0xffffffffcccccccc target 6 nodeState240 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c78231c7863823a2ba2b8234980870870c708728f28f087823087087923797917a7aa5c9171d878f78f1d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group239_1States : List Position := (readCodes 1 0x553).map (stepNumber 0xffffffffcccccccc nodeState239)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group239_1 : verifiedNodes 0xffffffffcccccccc target 6 group239_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 1094, 3142]] (by decide +kernel)

def nodeState241 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound241 : excluded 0xffffffffcccccccc target 6 nodeState241 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x7a069c82369cc631c79271c782349849869c4d80871c73c71c71cf1c79171c79261c778f1c71d7)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group239_2States : List Position := (readCodes 6 0xb65765664464663463).map (stepNumber 0xffffffffcccccccc nodeState239)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group239_2 : verifiedNodes 0xffffffffcccccccc target 6 group239_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 35, 1127], .cut 6 [133, 2083, 1127], .cut 29 [129, 1061], .cut 45 [133, 1094], .cut 1 [133, 2085, 1127], .cut 15 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound239 : excluded 0xffffffffcccccccc target 7 nodeState239 :=
  joinSelected (ps := (group239_0States ++ ([nodeState240] ++ (group239_1States ++ ([nodeState241] ++ (group239_2States ++ [])))))) (codes := (readCodes 126 0x69cc74a7a874823000823823a7a823c74000c648641c71c7823bb08238231c71c7864bb08634d8a7a4d8087000087087a7a0874d80004d84d80004d80871c70870870000874d81c70c7bab823823087927087087823087bab9279234dc0004dc797a7a7977970007974dca7a4dc4dc1c71c77973cf3c77971c71c74dc3cf1cfba7823823797a2b797797823797ba7a2ba237970870874dc28f08f4dc08708779728f287000000000917a7a917917000917000a7aa5c0000001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group239_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState240] from ⟨nodeBound240, True.intro⟩) (verified_append group239_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState241] from ⟨nodeBound241, True.intro⟩) (verified_append group239_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
