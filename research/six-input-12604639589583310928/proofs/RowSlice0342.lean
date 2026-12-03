import RowSlice0341

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState637 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group637_0States : List Position := (readCodes 1 0x170).map (stepNumber 0xffffffffcccccccc nodeState637)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group637_0 : verifiedNodes 0xffffffffcccccccc target 6 group637_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [3076]] (by decide +kernel)

def nodeState638 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group638_0States : List Position := (readCodes 2 0x161340).map (stepNumber 0xffffffffcccccccc nodeState638)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group638_0 : verifiedNodes 0xffffffffcccccccc target 5 group638_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1028, 3078], .cut 34 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound638 : excluded 0xffffffffcccccccc target 6 nodeState638 :=
  joinSelected (ps := (group638_0States ++ [])) (codes := (readCodes 61 0x1c769c9261c74f40a30a34f41c70a31c70e34f60e60e64f60a61c7bab1c70a30e60a3923797ba7ba77971c73c71c71cf0a37977972a37974dc4dc79778f2dc00078f1c778f1c71d70a378f78f4a378ffab0e678f7877871d878f000)) (by decide) (by decide) (by decide +kernel) (verified_append group638_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group637_1States : List Position := (readCodes 1 0x172).map (stepNumber 0xffffffffcccccccc nodeState637)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group637_1 : verifiedNodes 0xffffffffcccccccc target 6 group637_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound637 : excluded 0xffffffffcccccccc target 7 nodeState637 :=
  joinSelected (ps := (group637_0States ++ ([nodeState638] ++ (group637_1States ++ [])))) (codes := (readCodes 81 0x1c769c9261c7c74823823c748241c78231c7c76866866c768261c7bab1c7823866823923797ba7ba77971c73c71c71cf79782b8237977974dc4dc79778f2dc00078f1c778f1c71d778f83382378f78ffab86678f7877871d878f4f40a30a34f41c70a31c70e30000a70a38667970a37972a378f0a378f4a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group637_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState638] from ⟨nodeBound638, True.intro⟩) (verified_append group637_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group633_1States : List Position := (readCodes 12 0x673573473b72772b62662771671571471b70).map (stepNumber 0xffffffffcccccccc nodeState633)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group633_1 : verifiedNodes 0xffffffffcccccccc target 7 group633_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [2117], .cut 0 [2117], .cut 36 [2117], .cut 0 [2117], .cut 36 [2117], .cut 15 [2117], .cut 34 [2117], .cut 1 [2117, 3109], .cut 34 [2117], .cut 3 [2117, 36], .cut 45 [2117], .cut 3 [2117, 2084]] (by decide +kernel)

def nodeState639 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group639_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xffffffffcccccccc nodeState639)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group639_0 : verifiedNodes 0xffffffffcccccccc target 6 group639_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [2117], .cut 158 [1125], .cut 112 [], .cut 147 [1125]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound639 : excluded 0xffffffffcccccccc target 7 nodeState639 :=
  joinSelected (ps := (group639_0States ++ [])) (codes := (readCodes 37 0x3cf1c73cf1c78241c78231c7823a2ba2b8238261c7bab1c7866babbab8668238668239237971d878f78f1d80a32ab2ab0a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group639_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group633_2States : List Position := (readCodes 1 0x564).map (stepNumber 0xffffffffcccccccc nodeState633)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group633_2 : verifiedNodes 0xffffffffcccccccc target 7 group633_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 3109]] (by decide +kernel)

def nodeState640 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound640 : excluded 0xffffffffcccccccc target 7 nodeState640 :=
  joinSelected (ps := []) (codes := (readCodes 30 0x7a0c3469c82369c8231c79261c769c82669cc76bab1c73c71c71cf1c778f1c71d71c79261c70a31c79261c7926)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def group633_3States : List Position := (readCodes 10 0xb76776775675575475774674574474).map (stepNumber 0xffffffffcccccccc nodeState633)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group633_3 : verifiedNodes 0xffffffffcccccccc target 7 group633_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 35], .cut 27 [2117], .cut 6 [2117, 2083], .cut 27 [2117], .cut 48 [2117], .cut 48 [2117, 1061], .cut 48 [2117], .cut 16 [2084, 1060], .cut 1 [2117, 2085], .cut 15 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound633 : excluded 0xffffffffcccccccc target 8 nodeState633 :=
  joinSelected (ps := (group633_0States ++ ([nodeState634] ++ ([nodeState637] ++ (group633_1States ++ ([nodeState639] ++ (group633_2States ++ ([nodeState640] ++ (group633_3States ++ []))))))))) (codes := (readCodes 144 0x69cc74000c74823000823823000823c74000c748649268248231c71c78239268238641c71c7c76000c76866000866866000866c76000c76866000826bab1c71c7bab000bab8661c71c7bab823823866927866866823823bab9279234dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7970000001d80001c71c778f00078f4f40004f40a30000a30a30000a34f40004f4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group633_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState634] from ⟨nodeBound634, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState637] from ⟨nodeBound637, True.intro⟩) (verified_append group633_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState639] from ⟨nodeBound639, True.intro⟩) (verified_append group633_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState640] from ⟨nodeBound640, True.intro⟩) (verified_append group633_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group401_11States : List Position := (readCodes 3 0xc43f62e62).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_11 : verifiedNodes 0xffffffffcccccccc target 8 group401_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117], .cut 34 [2117], .cut 50 [2117]] (by decide +kernel)

def nodeState641 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group641_0States : List Position := (readCodes 25 0x643752652552452b51751351651551851451051b50750350a50650250950550150850450050).map (stepNumber 0xffffffffcccccccc nodeState641)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group641_0 : verifiedNodes 0xffffffffcccccccc target 7 group641_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [2117], .cut 8 [], .cut 8 [1093], .cut 9 [2117], .cut 8 [1093], .cut 8 [2117], .cut 8 [2117], .cut 8 [2117], .cut 8 [], .cut 8 [2117], .cut 8 [], .cut 12 [101], .cut 12 [101], .cut 51 [1091], .cut 9 [2117], .cut 8 [2117], .cut 9 [2117], .cut 9 [2117], .cut 78 [], .cut 3 [2117, 101], .cut 13 [69], .cut 3 [2117, 2149], .cut 13 [69], .cut 8 [2117]] (by decide +kernel)

def group641_1States : List Position := (readCodes 15 0x965865465065a74974b64864b54754a73973b53753b43).map (stepNumber 0xffffffffcccccccc nodeState641)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group641_1 : verifiedNodes 0xffffffffcccccccc target 7 group641_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2117], .cut 1 [2117, 3172], .cut 38 [2117], .cut 77 [2117], .cut 56 [2117, 1124], .cut 1 [2117, 2148], .cut 8 [2117], .cut 24 [2117, 1124], .cut 24 [2117, 1124], .cut 27 [2117, 1124], .cut 38 [2117], .cut 1 [2117], .cut 1 [2117, 1124], .cut 1 [2117], .cut 1 [2117, 1124]] (by decide +kernel)

def nodeState642 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group642_0States : List Position := (readCodes 15 0x754554b41741341541841b40740340a40940540140840).map (stepNumber 0xffffffffcccccccc nodeState642)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group642_0 : verifiedNodes 0xffffffffcccccccc target 6 group642_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3137], .cut 9 [], .cut 9 [2117], .cut 9 [2115, 1088], .cut 8 [2117, 3170], .cut 8 [3137], .cut 8 [2117, 3170], .cut 8 [3137], .cut 51 [2082], .cut 9 [2117], .cut 9 [2117, 1094], .cut 9 [2117, 1094], .cut 51 [2082], .cut 24 [2117, 1124, 2144], .cut 24 [2117, 1124, 2144]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
