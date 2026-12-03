import ElevenBranch35

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group107_2States : List Position := (readCodes 32 0xe53d53c53f43e43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61b61761d60960560d50950550).map (stepNumber 0xffffffffffffffff nodeState107)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group107_2 : verifiedNodes 0xffffffffffffffff target 7 group107_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 24 [], .cut 43 [], .cut 43 [], .cut 84 [3075], .cut 19 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 84 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 43 [], .cut 43 [], .cut 43 []] (by decide +kernel)

def group107_3States : List Position := (readCodes 17 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53).map (stepNumber 0xffffffffffffffff nodeState107)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group107_3 : verifiedNodes 0xffffffffffffffff target 7 group107_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound107 : excluded 0xffffffffffffffff target 8 nodeState107 :=
  joinSelected (ps := (group107_0States ++ ([nodeState108] ++ (group107_1States ++ ([nodeState109] ++ (group107_2States ++ (group107_3States ++ []))))))) (codes := (readCodes 224 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600000582300500086692786600086682382300000592700500045a92645a000715b2e71500071592671500045ab2e45a000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600070d82370d000a7ac33833000a7a82382300070dc3370d00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d00000000002400000000014500000000000000000045645600000000500500000045645600000000500500000045a45a00000071571500000045a45a00000071571500000015615600000070d70d00000015615600000070d70d000000000064)) (by decide) (by decide) (by decide +kernel) (verified_append group107_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState108] from ⟨nodeBound108, True.intro⟩) (verified_append group107_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState109] from ⟨nodeBound109, True.intro⟩) (verified_append group107_2 (verified_append group107_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))))

def group99_2States : List Position := (readCodes 7 0xd31c31f21e21d21c21f50).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_2 : verifiedNodes 0xffffffffffffffff target 8 group99_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 45 [], .cut 66 [], .cut 66 [], .cut 45 [], .cut 108 [3109], .cut 42 [3109]] (by decide +kernel)

def nodeState110 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def group110_0States : List Position := (readCodes 32 0xc61861f51b51e51a51d51951c51851d41941541f31b31e31a31d31931c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState110)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group110_0 : verifiedNodes 0xffffffffffffffff target 7 group110_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 32 [], .cut 24 [], .cut 13 [3107], .cut 32 [], .cut 13 [3107], .cut 24 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 65 [], .cut 32 [], .cut 32 [], .cut 13 [3107], .cut 2 [], .cut 32 [], .cut 65 [], .cut 13 [3107], .cut 30 [], .cut 30 [], .cut 30 [], .cut 43 [], .cut 33 [], .cut 32 [], .cut 13 [3107], .cut 32 [], .cut 32 [], .cut 43 [], .cut 33 [], .cut 2 [], .cut 32 []] (by decide +kernel)

def group110_1States : List Position := (readCodes 32 0xc54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62d62962c62f52e52d52c52f42b42742f61b61e61a61d61961).map (stepNumber 0xffffffffffffffff nodeState110)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group110_1 : verifiedNodes 0xffffffffffffffff target 7 group110_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 13 [3107], .cut 43 [], .cut 56 [], .cut 32 [], .cut 13 [3107], .cut 30 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 30 [], .cut 30 [], .cut 33 [], .cut 56 [], .cut 32 [], .cut 30 [], .cut 2 [], .cut 56 [], .cut 30 [], .cut 33 [], .cut 32 [], .cut 32 [], .cut 33 [], .cut 33 [], .cut 32 [], .cut 32 [], .cut 33 [], .cut 109 [], .cut 56 [], .cut 56 [], .cut 15 [3106], .cut 33 []] (by decide +kernel)

def group110_2States : List Position := (readCodes 11 0xf65e65d65c65f64e64d64c64f54e54d54).map (stepNumber 0xffffffffffffffff nodeState110)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group110_2 : verifiedNodes 0xffffffffffffffff target 7 group110_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 56 [], .cut 33 [], .cut 32 [], .cut 33 [], .cut 56 [], .cut 33 [], .cut 56 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound110 : excluded 0xffffffffffffffff target 8 nodeState110 :=
  joinSelected (ps := (group110_0States ++ (group110_1States ++ (group110_2States ++ [])))) (codes := (readCodes 204 0x86492682400082314514500082392682300086414514500045661a41600041514514500041561a415000456145145000415823415000c76927927000c7682382300041592741500045a14514500071534d34500071514514500045a34d14d000715823715000c7aa2b82b000c7a823823000715a2b71500071541541500045afbb45a00045a415415000715fbb61500025a14514500000061a21a00000014514500025a61a25a00025a82325a000a7ac33833000a7a82382300025ac3325a00000000001500000014514500000061a61a00000014514500000061a61a000000927927000000823823000000927927000000823823000000000005000000ba7ba7000000715715000000ba7ba700000071571500000000070d000023000023000b8d000b8d000b8d000b8d000023000023)) (by decide) (by decide) (by decide +kernel) (verified_append group110_0 (verified_append group110_1 (verified_append group110_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group99_3States : List Position := (readCodes 5 0xf41e41d41c41f31).map (stepNumber 0xffffffffffffffff nodeState99)


end SixInput128114.RootEleven
