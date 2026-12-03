import RowSlice0386

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group892_0States : List Position := (readCodes 3 0x53350150).map (stepNumber 0xffffffffcccccccc nodeState892)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group892_0 : verifiedNodes 0xffffffffcccccccc target 6 group892_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1091], .cut 78 [1124], .cut 6 [5]] (by decide +kernel)

def nodeState893 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group893_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState893)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group893_0 : verifiedNodes 0xffffffffcccccccc target 5 group893_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1091, 2112], .cut 51 [1124, 2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound893 : excluded 0xffffffffcccccccc target 6 nodeState893 :=
  joinSelected (ps := (group893_0States ++ [])) (codes := (readCodes 24 0x86382382382408708f0878667977974dcc7a8231d81d83d81e68230e4823000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group893_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound892 : excluded 0xffffffffcccccccc target 7 nodeState892 :=
  joinSelected (ps := (group892_0States ++ ([nodeState893] ++ []))) (codes := (readCodes 49 0x824823823863926ba7926b26823000823b274d80870874d808786682308708f4dcc3a9264dc4dcc7a8234dc7977974dc0000874dc087697ba71d81d83d81f00e40e4ba7000ba7000ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group892_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState893] from ⟨nodeBound893, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group884_2States : List Position := (readCodes 15 0x974874b64a64964864b54a54954854b73873a63963a53).map (stepNumber 0xffffffffcccccccc nodeState884)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group884_2 : verifiedNodes 0xffffffffcccccccc target 7 group884_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1157], .cut 1 [5, 1157], .cut 40 [5, 1157], .cut 41 [5, 1157], .cut 42 [5], .cut 6 [5, 100], .cut 13 [5], .cut 13 [5], .cut 6 [5, 3172], .cut 1 [5], .cut 1 [5, 1157], .cut 16 [4, 1124], .cut 1 [5], .cut 34 [5], .cut 45 [2053]] (by decide +kernel)

def nodeState894 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group894_0States : List Position := (readCodes 4 0x143331031130).map (stepNumber 0xffffffffcccccccc nodeState894)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group894_0 : verifiedNodes 0xffffffffcccccccc target 6 group894_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [1029], .cut 0 [2053, 38], .cut 36 [3232], .cut 15 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound894 : excluded 0xffffffffcccccccc target 7 nodeState894 :=
  joinSelected (ps := (group894_0States ++ [])) (codes := (readCodes 34 0x8648238238644d80870874d80878668230879268648238648234d80874d80874dc79700079778f1d81d878f0000e40e4000000)) (by decide) (by decide) (by decide +kernel) (verified_append group894_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group884_3States : List Position := (readCodes 1 0xb74).map (stepNumber 0xffffffffcccccccc nodeState884)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group884_3 : verifiedNodes 0xffffffffcccccccc target 7 group884_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound884 : excluded 0xffffffffcccccccc target 8 nodeState884 :=
  joinSelected (ps := (group884_0States ++ ([nodeState885] ++ (group884_1States ++ ([nodeState892] ++ (group884_2States ++ ([nodeState894] ++ (group884_3States ++ [])))))))) (codes := (readCodes 180 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d8087823087866927866866823823087927087000926926000e3ae3a000926926000e3ae3a000823823000e3be3b000823823000e3be3b000087087000fbbfbb000087087000fbbfbb000926926ba7b2eba7ba7926926000b2eb26ba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f2870000007971d89261d8000d369360009269261d8d361d81d88231d8000c338330008238231d8c331d81d80870870004970970000870871d849748700000078f000ba7ba71d80001d80000000000e40000e40e40000e4000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group884_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState885] from ⟨nodeBound885, True.intro⟩) (verified_append group884_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState892] from ⟨nodeBound892, True.intro⟩) (verified_append group884_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState894] from ⟨nodeBound894, True.intro⟩) (verified_append group884_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group776_4States : List Position := (readCodes 15 0xc43f62e62d62c62f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_4 : verifiedNodes 0xffffffffcccccccc target 8 group776_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5], .cut 3 [5], .cut 6 [5], .cut 13 [5], .cut 6 [5], .cut 6 [5], .cut 48 [5], .cut 48 [5], .cut 19 [5], .cut 48 [5], .cut 33 [5], .cut 73 [], .cut 15 [5], .cut 34 [5], .cut 50 [5]] (by decide +kernel)

def nodeState895 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group895_0States : List Position := (readCodes 25 0x973b53753b43643752652552452751651551451b50750350a50650250950550150850450050).map (stepNumber 0xffffffffcccccccc nodeState895)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group895_0 : verifiedNodes 0xffffffffcccccccc target 7 group895_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [], .cut 51 [5], .cut 51 [1091], .cut 55 [], .cut 62 [1091], .cut 55 [], .cut 69 [], .cut 69 [5], .cut 69 [1091], .cut 78 [], .cut 62 [1091], .cut 78 [], .cut 51 [5], .cut 9 [5], .cut 69 [5], .cut 9 [5], .cut 3 [5, 101], .cut 13 [5], .cut 3 [5, 2149], .cut 13 [5], .cut 8 [5], .cut 38 [5], .cut 1 [5, 3172], .cut 38 [5], .cut 77 [2053]] (by decide +kernel)

def group895_1States : List Position := (readCodes 7 0x965865465065b54754a73).map (stepNumber 0xffffffffcccccccc nodeState895)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group895_1 : verifiedNodes 0xffffffffcccccccc target 7 group895_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5, 1124], .cut 1 [5, 2148], .cut 8 [5], .cut 1 [5], .cut 1 [5, 1124], .cut 1 [5], .cut 1 [5, 1124]] (by decide +kernel)

def nodeState896 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group896_0States : List Position := (readCodes 10 0x741541b40740340a40940540140840).map (stepNumber 0xffffffffcccccccc nodeState896)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group896_0 : verifiedNodes 0xffffffffcccccccc target 6 group896_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082], .cut 55 [], .cut 62 [1091, 2112], .cut 55 [], .cut 69 [1091, 2112], .cut 51 [2082], .cut 62 [1091, 2112], .cut 51 [2082], .cut 9 [5], .cut 9 [5, 1094]] (by decide +kernel)

def nodeState897 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound897 : excluded 0xffffffffcccccccc target 6 nodeState897 :=
  joinSelected (ps := []) (codes := (readCodes 18 0x8260870878668639264dc4dcb263e078f78f3e03ee0e3f20f203cf)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState898 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511140004000], 5841539326206296064, 922126094231669964, 6148914690950186052, 3)

def group898_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState898)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group898_0 : verifiedNodes 0xffffffffcccccccc target 5 group898_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound898 : excluded 0xffffffffcccccccc target 6 nodeState898 :=
  joinSelected (ps := (group898_0States ++ [])) (codes := (readCodes 21 0x87826e3a0878234dc92e9264dc1d878f78f1d80e3926f20f201c73cf0001c7)) (by decide) (by decide) (by decide +kernel) (verified_append group898_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound896 : excluded 0xffffffffcccccccc target 7 nodeState896 :=
  joinSelected (ps := (group896_0States ++ ([nodeState897] ++ ([nodeState898] ++ [])))) (codes := (readCodes 72 0x86400086382392682382300082386492682492708708782386628f823087087927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378f3ee0001e60e48238230e40000e43ee823823000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group896_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState897] from ⟨nodeBound897, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState898] from ⟨nodeBound898, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
