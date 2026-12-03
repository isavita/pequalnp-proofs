import RowSlice0395

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group908_2States : List Position := (readCodes 10 0xc32f61b61761d60960560d50950550).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_2 : verifiedNodes 0xffffffffcccccccc target 8 group908_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [], .cut 16 [2052], .cut 16 [2052], .cut 36 [], .cut 1 [1029], .cut 36 [], .cut 36 [], .cut 36 [], .cut 36 [], .cut 3 [2053]] (by decide +kernel)

def nodeState938 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group938_0States : List Position := (readCodes 25 0x972a62962a52952b42742b32632741641541441b40740340a40640240940540140840440040).map (stepNumber 0xffffffffcccccccc nodeState938)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group938_0 : verifiedNodes 0xffffffffcccccccc target 7 group938_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2053], .cut 0 [2053], .cut 35 [1124], .cut 0 [1124], .cut 35 [1124], .cut 0 [1124], .cut 0 [], .cut 0 [2053], .cut 0 [1124], .cut 188 [], .cut 35 [1124], .cut 43 [2053], .cut 0 [2053], .cut 7 [2053], .cut 0 [2053], .cut 7 [2053], .cut 3 [2053, 1157], .cut 3 [2053, 1157], .cut 1 [2053, 3205], .cut 3 [2053, 1157], .cut 13 [2053, 1157], .cut 6 [2053, 1157], .cut 48 [2053, 1157], .cut 19 [2053, 1157], .cut 168 [1124]] (by decide +kernel)

def group938_1States : List Position := (readCodes 3 0xb43743a72).map (stepNumber 0xffffffffcccccccc nodeState938)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group938_1 : verifiedNodes 0xffffffffcccccccc target 7 group938_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2053, 1157], .cut 1 [2053, 2181], .cut 3 [2053, 1157]] (by decide +kernel)

def nodeState939 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group939_0States : List Position := (readCodes 3 0x53350150).map (stepNumber 0xffffffffcccccccc nodeState939)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group939_0 : verifiedNodes 0xffffffffcccccccc target 6 group939_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1124, 1124], .cut 38 [1124], .cut 6 [2053]] (by decide +kernel)

def nodeState940 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group940_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState940)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group940_0 : verifiedNodes 0xffffffffcccccccc target 5 group940_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1124, 1124, 2144], .cut 38 [1124, 2116]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound940 : excluded 0xffffffffcccccccc target 6 nodeState940 :=
  joinSelected (ps := (group940_0States ++ [])) (codes := (readCodes 24 0x86382382382408708f0878667977974dcc7a8231d81d83d89079070a390f000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group940_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound939 : excluded 0xffffffffcccccccc target 7 nodeState939 :=
  joinSelected (ps := (group939_0States ++ ([nodeState940] ++ []))) (codes := (readCodes 49 0x824823823863926ba7926b26823000823b274d80870874d808786682308708f4dcc3a9264dc4dcc7a8234dc7977974dc0000874dc087697ba71d81d83d8b87b870a3b8f000ba7000ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group939_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState940] from ⟨nodeBound940, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group938_2States : List Position := (readCodes 17 0xb74a74974874b64a64964864b54a54954854b73873a63963a53).map (stepNumber 0xffffffffcccccccc nodeState938)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group938_2 : verifiedNodes 0xffffffffcccccccc target 7 group938_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1157], .cut 1 [2053, 1157], .cut 40 [2053, 1157], .cut 41 [2053, 1157], .cut 42 [2053], .cut 6 [2053, 100], .cut 13 [2053], .cut 13 [2053], .cut 6 [2053, 3172], .cut 1 [2053], .cut 1 [2053, 1157], .cut 16 [2052, 1124], .cut 1 [2053], .cut 34 [2053], .cut 168 [1027], .cut 168 [2051], .cut 34 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound938 : excluded 0xffffffffcccccccc target 8 nodeState938 :=
  joinSelected (ps := (group938_0States ++ (group938_1States ++ ([nodeState939] ++ (group938_2States ++ []))))) (codes := (readCodes 180 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d8087823087866927866866823823087927087000926926000e3ae3a000926926000e3ae3a000823823000e3be3b000823823000e3be3b000087087000fbbfbb000087087000fbbfbb000926926ba7b2eba7ba7926926000b2eb26ba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f2870000007971d89261d8000d369360009269261d8d361d81d88231d8000c338330008238231d8c331d81d80870870004970970000870871d849748700000078f000ba7ba71d80001d86bb0006bbb8f000b8fb8f000b8f6bb0006bb000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group938_0 (verified_append group938_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState939] from ⟨nodeBound939, True.intro⟩) (verified_append group938_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group908_3States : List Position := (readCodes 15 0xc43f62e62d62c62f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_3 : verifiedNodes 0xffffffffcccccccc target 8 group908_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2053], .cut 3 [2053], .cut 6 [2053], .cut 13 [2053], .cut 6 [2053], .cut 6 [2053], .cut 48 [2053], .cut 48 [2053], .cut 19 [2053], .cut 48 [2053], .cut 33 [2053], .cut 168 [], .cut 15 [2053], .cut 34 [2053], .cut 50 [2053]] (by decide +kernel)

def nodeState941 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group941_0States : List Position := (readCodes 25 0x973b53753b43643752652552452751651551451b50750350a50650250950550150850450050).map (stepNumber 0xffffffffcccccccc nodeState941)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group941_0 : verifiedNodes 0xffffffffcccccccc target 7 group941_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [5], .cut 27 [5], .cut 129 [1091], .cut 27 [1091], .cut 35 [1091], .cut 27 [1091], .cut 27 [], .cut 27 [5], .cut 27 [1091], .cut 38 [], .cut 35 [1091], .cut 38 [], .cut 51 [2053], .cut 9 [2053], .cut 112 [2117], .cut 9 [2053], .cut 3 [2053, 101], .cut 13 [2053], .cut 3 [2053, 2149], .cut 13 [2053], .cut 8 [2053], .cut 38 [2053], .cut 1 [2053, 3172], .cut 38 [2053], .cut 77 [5]] (by decide +kernel)

def group941_1States : List Position := (readCodes 7 0x965865465065b54754a73).map (stepNumber 0xffffffffcccccccc nodeState941)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group941_1 : verifiedNodes 0xffffffffcccccccc target 7 group941_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053, 1124], .cut 1 [2053, 2148], .cut 8 [2053], .cut 1 [2053], .cut 1 [2053, 1124], .cut 1 [2053], .cut 1 [2053, 1124]] (by decide +kernel)

def nodeState942 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group942_0States : List Position := (readCodes 11 0x564741541b40740340a40940540140840).map (stepNumber 0xffffffffcccccccc nodeState942)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group942_0 : verifiedNodes 0xffffffffcccccccc target 6 group942_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 129 [1091, 2112], .cut 27 [1091, 2112], .cut 35 [1091, 2112], .cut 27 [1091, 2112], .cut 27 [1091, 2112], .cut 38 [2083], .cut 35 [1091, 2112], .cut 38 [2083], .cut 9 [2053], .cut 9 [2053, 1094], .cut 215 [1091, 2112]] (by decide +kernel)

def nodeState943 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511140004000], 5841539326206296064, 922126094231669964, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound943 : excluded 0xffffffffcccccccc target 6 nodeState943 :=
  joinSelected (ps := []) (codes := (readCodes 18 0x87826e3a0878234dc92e9264dc1d878f78f1d80a3b0fb0f0a33cf)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound942 : excluded 0xffffffffcccccccc target 7 nodeState942 :=
  joinSelected (ps := (group942_0States ++ ([nodeState943] ++ []))) (codes := (readCodes 72 0x86400086382392682382300082386492682492708708782386628f823087087927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378fb0f0009070a38239070a30000a3b0f823b0f000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group942_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState943] from ⟨nodeBound943, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
