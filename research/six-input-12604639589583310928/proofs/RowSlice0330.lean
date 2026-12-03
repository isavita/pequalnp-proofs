import RowSlice0329

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState574 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group574_0States : List Position := (readCodes 3 0x131350140).map (stepNumber 0xffffffffcccccccc nodeState574)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group574_0 : verifiedNodes 0xffffffffcccccccc target 5 group574_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1124, 3075, 1127], .cut 12 [1124, 3078], .cut 8 [2117, 1157, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound574 : excluded 0xffffffffcccccccc target 6 nodeState574 :=
  joinSelected (ps := (group574_0States ++ [])) (codes := (readCodes 67 0x1c70a31c70e369c1c769c1c70a30e60a39239261c79261c70a36bb0a36bb0e6fbb0e6fbb1c73c71c71cf0a37977972a3797ba30e67977974dcba77971c778f1c71d70a378f78f4a378f0f60e678f78f2dc00078f7877871d878f1c769c1c769c000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group574_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group572_1States : List Position := (readCodes 13 0xb32732a61961b51851a41941b31731b21621b30).map (stepNumber 0xffffffffcccccccc nodeState572)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group572_1 : verifiedNodes 0xffffffffcccccccc target 6 group572_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [2117, 1094], .cut 3 [2117, 1157, 1127], .cut 3 [2117, 1157, 1127], .cut 1 [2117, 3205, 1127], .cut 3 [2117, 1157, 1127], .cut 13 [69, 1157, 1127], .cut 6 [2117, 1157, 1127], .cut 29 [2113, 1157], .cut 43 [2117, 1094], .cut 45 [2117, 1094], .cut 15 [2117, 1157, 1127], .cut 1 [2117, 2181, 1127], .cut 3 [2117, 1157, 1127]] (by decide +kernel)

def nodeState575 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group575_0States : List Position := (readCodes 3 0x254042032).map (stepNumber 0xffffffffcccccccc nodeState575)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group575_0 : verifiedNodes 0xffffffffcccccccc target 5 group575_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 100, 1157, 1160], .cut 6 [2117, 1094], .cut 9 [2117, 2212, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound575 : excluded 0xffffffffcccccccc target 6 nodeState575 :=
  joinSelected (ps := (group575_0States ++ [])) (codes := (readCodes 45 0x1c70a31c70e31c73c71c71cf0a30000a3b2769c1c769c1c70a30e60a3923ba31c749c1c74dc0a34dc4dc6b37977974dc0000e64dc4dc000ba71d81d83d8b0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group575_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group572_2States : List Position := (readCodes 15 0x963863b53a53953853b43a43943843b62862a52952a42).map (stepNumber 0xffffffffcccccccc nodeState572)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group572_2 : verifiedNodes 0xffffffffcccccccc target 6 group572_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1157, 1127], .cut 9 [2117, 2212, 1127], .cut 8 [2117, 1157, 1127], .cut 41 [2117, 1157, 1127], .cut 42 [2117, 1094], .cut 6 [2117, 100, 1127], .cut 13 [69, 1094], .cut 13 [69, 1094], .cut 6 [2117, 3172, 1127], .cut 29 [2113, 1157], .cut 7 [2117, 1094], .cut 7 [2117, 1094], .cut 43 [2117, 1094], .cut 34 [2117, 1094], .cut 45 [2117, 1094]] (by decide +kernel)

def nodeState576 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group576_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState576)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group576_0 : verifiedNodes 0xffffffffcccccccc target 5 group576_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound576 : excluded 0xffffffffcccccccc target 6 nodeState576 :=
  joinSelected (ps := (group576_0States ++ [])) (codes := (readCodes 33 0x69c0a369c0e469c7a069cf1c0a30e60a39231c70e40a30e40a30e6bab0e6bab4dc79700079778f1d81d878f9071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group576_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group572_3States : List Position := (readCodes 1 0xb63).map (stepNumber 0xffffffffcccccccc nodeState572)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group572_3 : verifiedNodes 0xffffffffcccccccc target 6 group572_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound572 : excluded 0xffffffffcccccccc target 7 nodeState572 :=
  joinSelected (ps := (group572_0States ++ ([nodeState573] ++ ([nodeState574] ++ (group572_1States ++ ([nodeState575] ++ (group572_2States ++ ([nodeState576] ++ (group572_3States ++ []))))))))) (codes := (readCodes 168 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279230001c71c700069c69c0001c71c700069c69c0000a30a30006bb6bb0000a30a30006bb6bb0000e60e6000fbbfbb0000e60e6000fbbfbb0001c71c7ba73cf3c7ba71c71c70003cf1cfba70a30a30002ab0ab0000a30a3ba72ab2a3ba70e6ba3000babba30000e60e6ba7bab2e60000007971d81c71c700069c69c0001c71c71d869c1d70000a30a31d84b31d81d80a31d80004b34a31d80e61d80004f60f60000e60e61d84f61d800000078f000ba7ba71d80001d8000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group572_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState573] from ⟨nodeBound573, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState574] from ⟨nodeBound574, True.intro⟩) (verified_append group572_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState575] from ⟨nodeBound575, True.intro⟩) (verified_append group572_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState576] from ⟨nodeBound576, True.intro⟩) (verified_append group572_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group571_1States : List Position := (readCodes 13 0xc51f41b41e41d41c41841f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_1 : verifiedNodes 0xffffffffcccccccc target 7 group571_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1094], .cut 3 [2117, 1094], .cut 6 [2117, 1094], .cut 13 [69, 1094], .cut 6 [2117, 1094], .cut 6 [2117, 1094], .cut 29 [2113], .cut 29 [2113], .cut 7 [2117, 1094], .cut 2 [2117, 1094], .cut 29 [2113], .cut 29 [2113], .cut 33 [2117, 1094]] (by decide +kernel)

def nodeState577 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group577_0States : List Position := (readCodes 5 0x660560860460060).map (stepNumber 0xffffffffcccccccc nodeState577)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group577_0 : verifiedNodes 0xffffffffcccccccc target 6 group577_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094], .cut 27 [2117, 1094], .cut 45 [2117, 1094], .cut 46 [2117, 1094], .cut 27 [2117, 1094]] (by decide +kernel)

def nodeState578 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group578_0States : List Position := (readCodes 12 0x653453752552742542a50950b30830a20920).map (stepNumber 0xffffffffcccccccc nodeState578)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group578_0 : verifiedNodes 0xffffffffcccccccc target 5 group578_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1061, 102, 1094, 3073], .cut 6 [1061, 2150, 1094, 3073], .cut 70 [1061, 3107], .cut 177 [1061, 2150], .cut 34 [1061, 2150, 3264], .cut 70 [1061, 3107], .cut 27 [1061, 2150, 3142, 1025], .cut 17 [1061, 3235], .cut 36 [1061, 2150], .cut 36 [1061, 1126], .cut 178 [1, 1094], .cut 46 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound578 : excluded 0xffffffffcccccccc target 6 nodeState578 :=
  joinSelected (ps := (group578_0States ++ [])) (codes := (readCodes 180 0x1c79071c79261e6d189269079071c71e61c74f49079070a30000a30a39079074f4000b8f0e41c71c70a3bb00a30a31c71c70e4bb00e34d80000870e69070870e60000e64d89079074d80004d8bab1c71c7bab0004d74d81c71c7bab0a30a34d89274d84d80a34d8bab927923797907907ba7b0f90fba7907907797b0fb074dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37974d87974dcbab4dc4dc4d84d8797bab79778f907907000d1791700090790778fd17d071d81c71c778f7a078f78f1c71c71d87a01d70000a30a378f4b378f78f0a378f0004b34a378f0e678f0004d84d80000e63dc78f4d878f78fba77871d87977871d8ba71d878f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group578_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState579 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group579_0States : List Position := (readCodes 1 0x161).map (stepNumber 0xffffffffcccccccc nodeState579)

end Rowsffffffffcccccccch11

end SixInput128114
