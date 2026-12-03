import ElevenBranch26

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group71_2States : List Position := (readCodes 7 0xd31c31f21e21d21c21f50).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_2 : verifiedNodes 0xffffffffffffffff target 8 group71_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 3 [], .cut 35 [1061], .cut 5 [1061], .cut 3 [], .cut 12 [], .cut 42 [1061]] (by decide +kernel)

def nodeState84 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def group84_0States : List Position := (readCodes 32 0xc61861f51b51e51a51d51951c51851d41941541f31b31e31a31d31931c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState84)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group84_0 : verifiedNodes 0xffffffffffffffff target 7 group84_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 23 [], .cut 24 [], .cut 13 [1059], .cut 4 [], .cut 13 [1059], .cut 24 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 26 [], .cut 64 [], .cut 79 [], .cut 13 [1059], .cut 79 [], .cut 21 [], .cut 26 [], .cut 13 [1059], .cut 58 [], .cut 58 [], .cut 13 [1059], .cut 12 [], .cut 23 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 13 [1059], .cut 2 [], .cut 23 []] (by decide +kernel)

def group84_1States : List Position := (readCodes 4 0xe61a61d61961).map (stepNumber 0xffffffffffffffff nodeState84)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group84_1 : verifiedNodes 0xffffffffffffffff target 7 group84_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1028], .cut 13 [1059], .cut 2 [], .cut 23 []] (by decide +kernel)

def nodeState85 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555050555550505, 0x5555555555555555], 6148826386708890885, 264913582878960, 6148914691236517205, 3)

def group85_0States : List Position := (readCodes 32 0x765754654554454763563753653553453752652552452a61661961461751a51651251951551451b41841750650550450).map (stepNumber 0xffffffffffffffff nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_0 : verifiedNodes 0xffffffffffffffff target 6 group85_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1059], .cut 24 [], .cut 28 [], .cut 13 [1059], .cut 31 [], .cut 13 [1059], .cut 20 [1060], .cut 29 [1028], .cut 13 [1059], .cut 22 [], .cut 22 [], .cut 13 [1059], .cut 19 [1027], .cut 13 [1059], .cut 13 [1059], .cut 13 [1059], .cut 31 [], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 34 [1061], .cut 20 [1060], .cut 13 [1059], .cut 29 [1028], .cut 19 [1027], .cut 13 [1059], .cut 13 [1059], .cut 13 [1059], .cut 22 [], .cut 31 [], .cut 22 [], .cut 13 [1059]] (by decide +kernel)

def group85_1States : List Position := (readCodes 1 0xb65).map (stepNumber 0xffffffffffffffff nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_1 : verifiedNodes 0xffffffffffffffff target 6 group85_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound85 : excluded 0xffffffffffffffff target 7 nodeState85 :=
  joinSelected (ps := (group85_0States ++ (group85_1States ++ []))) (codes := (readCodes 183 0x61a864145145823bb0823823145145864bb0864864000864823000823823000823864000864456000456415145145415000045456145045456000005415000005415000415456000456fbb823823415927415415823415fbb92792745a14514571534d34571514514545a34d14d45a00045a71500071571500071545a00045aba7823823715a2b715715823715ba7a2ba2371541541545aa6e45a45a415415715a6e61515614514500000093600014514515600015615600015600000000000000070d15600070d000823823156c33156156823156000c33c2315686601525a41501525a86625a15641541525aba705a156715715156ba715625a715715905000905d15000d15d15000d15905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group85_0 (verified_append group85_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group84_2States : List Position := (readCodes 32 0xf54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62d62962c62f52b52e52d52c52852f42b42742f61).map (stepNumber 0xffffffffffffffff nodeState84)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group84_2 : verifiedNodes 0xffffffffffffffff target 7 group84_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1059], .cut 58 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 58 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 13 [1059], .cut 23 [], .cut 25 [2116, 1094], .cut 13 [1059], .cut 2 [], .cut 23 [], .cut 13 [1059], .cut 22 [], .cut 21 [], .cut 21 [], .cut 22 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 21 [], .cut 64 [], .cut 21 [], .cut 64 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 []] (by decide +kernel)

def group84_3States : List Position := (readCodes 8 0xf65e65d65c65f64e64d64c64).map (stepNumber 0xffffffffffffffff nodeState84)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group84_3 : verifiedNodes 0xffffffffffffffff target 7 group84_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound84 : excluded 0xffffffffffffffff target 8 nodeState84 :=
  joinSelected (ps := (group84_0States ++ (group84_1States ++ ([nodeState85] ++ (group84_2States ++ (group84_3States ++ [])))))) (codes := (readCodes 204 0x864145145000823bb0823000823145145000864bb086300045661a41600041514514500041561a415000456145145000fbb823823000415927415000415823415000fbb92792700045a14514500071534d34500071514514500045a34d14d000ba7823823000715a2b715000715823715000ba7a2ba2300071541541500045afbb45a00045a415415000715fbb61500025a14514500000061a21a00000014514500025a61a25a00000082382300025ac3325a00025a82325a000000c33c2300000000001500000014514500000061a61a00000014514500000061a61a000000927927000000823823000000927927000000823823000000000005000000ba7ba7000000715715000000ba7ba700000071571500000000070d000d15000d15000905000905000905000905000d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group84_0 (verified_append group84_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState85] from ⟨nodeBound85, True.intro⟩) (verified_append group84_2 (verified_append group84_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group71_3States : List Position := (readCodes 7 0xf41b41e41d41c41841f31).map (stepNumber 0xffffffffffffffff nodeState71)


end SixInput128114.RootEleven
