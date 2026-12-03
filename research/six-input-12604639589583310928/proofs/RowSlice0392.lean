import RowSlice0391

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState915 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group915_0States : List Position := (readCodes 16 0xb32732a61961b51851a41941b31731b21621730630530430).map (stepNumber 0xffffffffcccccccc nodeState915)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group915_0 : verifiedNodes 0xffffffffcccccccc target 6 group915_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2053, 1088], .cut 7 [2053, 1088], .cut 0 [2053, 1088], .cut 7 [2053, 1088], .cut 3 [1124, 2086, 1120], .cut 3 [1124, 2086, 1120], .cut 1 [3172, 2086, 1120], .cut 3 [1124, 2086, 1120], .cut 13 [1124, 2086, 1120], .cut 6 [1124, 2086, 1120], .cut 207 [1124], .cut 207 [1124], .cut 168 [1124], .cut 15 [1124, 2086, 1120], .cut 1 [2148, 2086, 1120], .cut 3 [1124, 2086, 1120]] (by decide +kernel)

def nodeState916 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333388888888, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group916_0States : List Position := (readCodes 2 0x254042).map (stepNumber 0xffffffffcccccccc nodeState916)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group916_0 : verifiedNodes 0xffffffffcccccccc target 5 group916_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2053, 1088], .cut 38 [1124, 2116]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound916 : excluded 0xffffffffcccccccc target 6 nodeState916 :=
  joinSelected (ps := (group916_0States ++ [])) (codes := (readCodes 45 0x8248231c71c7926ba7926b26823000823b274d80870874d80874d84d808708f4dcc3a9264dc8234dc4dce337977974dc0000874dc087697ba71d81d83d8b87b870a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group916_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group915_1States : List Position := (readCodes 1 0xa42).map (stepNumber 0xffffffffcccccccc nodeState915)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group915_1 : verifiedNodes 0xffffffffcccccccc target 6 group915_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 2086, 1120]] (by decide +kernel)

def nodeState917 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x33ff33ff88cc88cc, 0x5555555544444444], 3746770587600324812, 71777214291247308, 3689348816173566088, 1)

def group917_0States : List Position := (readCodes 1 0x52).map (stepNumber 0xffffffffcccccccc nodeState917)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group917_0 : verifiedNodes 0xffffffffcccccccc target 5 group917_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound917 : excluded 0xffffffffcccccccc target 6 nodeState917 :=
  joinSelected (ps := (group917_0States ++ [])) (codes := (readCodes 45 0x926ba7926ba88248231c71c782b4d80870874d808f0870872870874d84d80874dcc3a9264dc7977974dc0008234dc4dce330874dc087fbbba71d81d8bb7b87b870a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group917_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group915_2States : List Position := (readCodes 15 0xb63a63963863b53a53953853b43a43943843b62862a52).map (stepNumber 0xffffffffcccccccc nodeState915)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group915_2 : verifiedNodes 0xffffffffcccccccc target 6 group915_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 2086, 1120], .cut 41 [1124, 2086, 1120], .cut 42 [2053, 1088], .cut 6 [67, 2086, 1120], .cut 13 [2053, 1088], .cut 13 [2053, 1088], .cut 6 [3139, 2086, 1120], .cut 207 [35], .cut 82 [2053, 3136], .cut 188 [1056], .cut 207 [3107], .cut 34 [2053, 1088], .cut 168 [1027], .cut 168 [2051], .cut 34 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound915 : excluded 0xffffffffcccccccc target 7 nodeState915 :=
  joinSelected (ps := (group915_0States ++ ([nodeState916] ++ (group915_1States ++ ([nodeState917] ++ (group915_2States ++ [])))))) (codes := (readCodes 168 0x864926824823bb08238239261c7864bb01c74d8e3a4d8087926087087e3a0874d89264d80878230874d89274d84d88234d8087927087000926926000e3ae3a000926926000e3ae3a000823823000e3be3b000823823000e3be3b000087087000fbbfbb000087087000fbbfbb000926926ba7b2eba7ba7926926000b2eb26ba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f2870000007971d89261d8000d369360009269261d8d361d80008238231d8c331d81d88231d8000c33c231d80870870004970970000870871d849748700000078f000ba7ba71d80001d86bb0006bbb8f000b8fb8f000b8f6bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group915_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState916] from ⟨nodeBound916, True.intro⟩) (verified_append group915_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState917] from ⟨nodeBound917, True.intro⟩) (verified_append group915_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group913_2States : List Position := (readCodes 15 0xc32f51e51d51c51f41e41d41c41f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_2 : verifiedNodes 0xffffffffcccccccc target 7 group913_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2053, 1088], .cut 3 [2053, 1088], .cut 6 [2053, 1088], .cut 13 [2053, 1088], .cut 6 [2053, 1088], .cut 6 [2053, 1088], .cut 207 [], .cut 188 [1056], .cut 207 [], .cut 207 [], .cut 33 [2053, 1088], .cut 168 [], .cut 15 [2053, 1088], .cut 34 [2053, 1088], .cut 50 [2053, 1088]] (by decide +kernel)

def nodeState918 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333388888888, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group918_0States : List Position := (readCodes 13 0x852b42742b32632741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState918)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group918_0 : verifiedNodes 0xffffffffcccccccc target 6 group918_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2053, 1088], .cut 9 [2053, 1088], .cut 112 [2117], .cut 9 [2053, 1088], .cut 3 [68, 2086, 1120], .cut 13 [2053, 1088], .cut 3 [2116, 2086, 1120], .cut 13 [2053, 1088], .cut 8 [2053, 1088], .cut 38 [2053, 1088], .cut 1 [3139, 2086, 1120], .cut 38 [2053, 1088], .cut 8 [2053, 1088]] (by decide +kernel)

def nodeState919 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3300330088008800, 0x3333333388888888, 0x5555555544444444], 3674993373309077504, 71777214291247308, 3689348816173566088, 3)

def group919_0States : List Position := (readCodes 1 0x243).map (stepNumber 0xffffffffcccccccc nodeState919)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group919_0 : verifiedNodes 0xffffffffcccccccc target 5 group919_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2053, 1088]] (by decide +kernel)

def nodeState920 : Position := ([0xcccccccc, 0xffff0000cccc, 0xccc0ccc04440444, 0xf0f0f0f0c0c0c0c, 0x3300330088008800, 0x5555555544444444], 922126094088537156, 1152657617735912652, 3689348816173566088, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound920 : excluded 0xffffffffcccccccc target 5 nodeState920 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x4dc1cf3cf1cf1c71c77971cfa2308708f08779778778782378f90790779790f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound919 : excluded 0xffffffffcccccccc target 6 nodeState919 :=
  joinSelected (ps := (group919_0States ++ ([nodeState920] ++ []))) (codes := (readCodes 42 0x8248231c71c74dc926b2e4dca23926797797ba87970008237977970004dc7974d80870874d80874d84d8087087a664dc08708f78f2dc0dc78fb8fc5c4dcb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group919_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState920] from ⟨nodeBound920, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group918_1States : List Position := (readCodes 6 0x454054b43743a62962).map (stepNumber 0xffffffffcccccccc nodeState918)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group918_1 : verifiedNodes 0xffffffffcccccccc target 6 group918_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [5, 1088], .cut 56 [1091, 2086, 1120], .cut 1 [2115, 2086, 1120], .cut 8 [2053, 1088], .cut 38 [35], .cut 38 [35]] (by decide +kernel)

def nodeState921 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x333033308880888, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 230531523647375496, 1152657617735912652, 3689348816173566088, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound921 : excluded 0xffffffffcccccccc target 6 nodeState921 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x926b303cf3cf926b2e926b2e8234d80874d80877974dc4dc79778f1d81d878fb8f1e61e6b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group918_2States : List Position := (readCodes 3 0x654254954).map (stepNumber 0xffffffffcccccccc nodeState918)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group918_2 : verifiedNodes 0xffffffffcccccccc target 6 group918_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [2053, 1088], .cut 38 [2083], .cut 38 [2083]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
