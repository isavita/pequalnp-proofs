import ElevenBranch27

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_3 : verifiedNodes 0xffffffffffffffff target 8 group71_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 106 [], .cut 106 [], .cut 47 [], .cut 47 [], .cut 106 [], .cut 106 []] (by decide +kernel)

def nodeState86 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group86_0States : List Position := (readCodes 21 0xc41841f31b31e31a31d31931c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_0 : verifiedNodes 0xffffffffffffffff target 7 group86_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 31 [], .cut 24 [], .cut 19 [1027], .cut 4 [], .cut 19 [1027], .cut 24 [], .cut 31 [], .cut 2 [], .cut 2 [], .cut 19 [1027], .cut 26 [], .cut 31 [], .cut 79 [], .cut 19 [1027], .cut 79 [], .cut 31 [], .cut 26 [], .cut 19 [1027], .cut 22 [], .cut 31 []] (by decide +kernel)

def nodeState87 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f5f5f0f0f5f5f, 0x33333333ffffffff, 0x5555555555555555], 1085190897098776415, 93823560602965, 1085102592571150095, 1)

def group87_0States : List Position := (readCodes 32 0xb64a64964864b54a54954854b63863b43743742642542442761a61961561b51851741641541441631431740640540440).map (stepNumber 0xffffffffffffffff nodeState87)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group87_0 : verifiedNodes 0xffffffffffffffff target 6 group87_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 18 [1061], .cut 19 [1027], .cut 24 [], .cut 19 [1027], .cut 19 [1027], .cut 19 [1027], .cut 22 [], .cut 29 [1028], .cut 20 [1060], .cut 12 [2], .cut 19 [1027], .cut 19 [1027], .cut 19 [1027], .cut 19 [1027], .cut 19 [1027], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 31 [], .cut 19 [1027], .cut 19 [1027], .cut 19 [1027], .cut 12 [2], .cut 18 [1061], .cut 22 [], .cut 19 [1027], .cut 19 [1027], .cut 29 [1028], .cut 29 [1028], .cut 19 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound87 : excluded 0xffffffffffffffff target 7 nodeState87 :=
  joinSelected (ps := (group87_0States ++ [])) (codes := (readCodes 183 0x86461a61a823fc082382361a61a864fc086300061a14500071e14500061a61a00071e71e000823823000d37d37000823823000d37d3700061a61a00571e00500561a00500071e045bab823823005927005005823005bab92792300000041545ad3641a71561a715715d3671545a61a716ba7823823715a2b715715823715ba7a2ba2371500071545a00045a45a00045a71500071571500500545a20d00d45a00500571520d20515600015600061a21a00000015515661a155000823823156c33156156823156000c33c2315600070d25a00070d25a00025a15600015615600500525a00025a25a00500515600040525aba705a156715715156ba715625a715715d15000d15905000905905000905d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group87_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group86_1States : List Position := (readCodes 32 0xc63f53e53d53c53f43e43d43c43f62762e62a62d62962562f61b61761f51b51e51a51d51951c51851f41b41e41a41d41).map (stepNumber 0xffffffffffffffff nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_1 : verifiedNodes 0xffffffffffffffff target 7 group86_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [1027], .cut 2 [], .cut 31 [], .cut 22 [], .cut 19 [1027], .cut 2 [], .cut 31 [], .cut 22 [], .cut 19 [1027], .cut 22 [], .cut 31 [], .cut 106 [3], .cut 19 [1027], .cut 58 [], .cut 58 [], .cut 19 [1027], .cut 58 [], .cut 51 [1028], .cut 19 [1027], .cut 2 [], .cut 19 [1027], .cut 58 [], .cut 19 [1027], .cut 64 [], .cut 58 [], .cut 64 [], .cut 58 [], .cut 58 [], .cut 31 [], .cut 31 [], .cut 58 [], .cut 31 []] (by decide +kernel)

def group86_2States : List Position := (readCodes 15 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63).map (stepNumber 0xffffffffffffffff nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_2 : verifiedNodes 0xffffffffffffffff target 7 group86_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [1027], .cut 19 [1027], .cut 31 [], .cut 12 [2], .cut 31 [], .cut 31 [], .cut 12 [2], .cut 31 [], .cut 19 [1027], .cut 19 [1027], .cut 31 [], .cut 31 [], .cut 19 [1027], .cut 19 [1027], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound86 : excluded 0xffffffffffffffff target 8 nodeState86 :=
  joinSelected (ps := (group86_0States ++ ([nodeState87] ++ (group86_1States ++ (group86_2States ++ []))))) (codes := (readCodes 180 0x86461a61a000823fc082300082361a61a000864fc086400045661a41600000571e00500000561a00500045671e455000bab823823000005927005000005823005000bab92792300045ad3641a00071561a715000715d3671500045a61a716000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d20500015600015600000061a61a000000000155000000000145000000823823000000864864000000823823000000864864000000005005000000415415000000005005000000415415000000ba7ba7000000715715000000ba7ba700000071571500000000070d000d15000d15000905000905000905000905000d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group86_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState87] from ⟨nodeBound87, True.intro⟩) (verified_append group86_1 (verified_append group86_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group71_4States : List Position := (readCodes 1 0xd51).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_4 : verifiedNodes 0xffffffffffffffff target 8 group71_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [1061]] (by decide +kernel)

def nodeState88 : Position := ([0xffffffff, 0xaaaa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 187647121205930, 281470681808895, 6148914691236517205, 2)

def group88_0States : List Position := (readCodes 25 0xc41841f31b31731331e31a31d31931531131c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_0 : verifiedNodes 0xffffffffffffffff target 7 group88_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 29 [1028], .cut 24 [], .cut 80 [], .cut 4 [], .cut 80 [], .cut 24 [], .cut 29 [1028], .cut 2 [], .cut 2 [], .cut 19 [1027], .cut 26 [], .cut 29 [1028], .cut 5 [1061], .cut 2 [], .cut 79 [], .cut 84 [1027], .cut 79 [], .cut 29 [1028], .cut 3 [], .cut 2 [], .cut 26 [], .cut 84 [1027], .cut 22 [], .cut 29 [1028]] (by decide +kernel)


end SixInput128114.RootEleven
