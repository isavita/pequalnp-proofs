import ElevenBranch47

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group138_3States : List Position := (readCodes 22 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group138_3 : verifiedNodes 0xffffffffffffffff target 8 group138_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 118 [2053], .cut 43 [], .cut 105 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 43 [], .cut 55 [], .cut 55 [], .cut 43 [], .cut 51 [], .cut 29 [], .cut 29 [], .cut 51 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound138 : excluded 0xffffffffffffffff target 9 nodeState138 :=
  joinSelected (ps := (group138_0States ++ ([nodeState139] ++ (group138_1States ++ (group138_2States ++ ([nodeState144] ++ (group138_3States ++ []))))))) (codes := (readCodes 236 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600008782300700000592700500000582300500008792708500045a92645a000715b2e71500071592671500045ab2e45a000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600078f82378d00070dc3370d00070d82370d00078fc3370f00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d0000000000a400000000014500000000000000000082382300000000000000000082382300000045645600000000500500000045645600000000500500000045a45a00000071571500000045a45a00000071571500000015615600000070d70d00000015615600000070d70d0000000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group138_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState139] from ⟨nodeBound139, True.intro⟩) (verified_append group138_1 (verified_append group138_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState144] from ⟨nodeBound144, True.intro⟩) (verified_append group138_3 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))

def nodeState145 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555500000000, 0x5555555555555555], 6148914689804861440, 4294967295, 6148914691236517205, 3)

def group145_0States : List Position := (readCodes 9 0xd31c31f21e21d21c21d50950550).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_0 : verifiedNodes 0xffffffffffffffff target 8 group145_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 91 [], .cut 91 [], .cut 14 [], .cut 65 [], .cut 35 [3077], .cut 5 [3077], .cut 65 [], .cut 14 [], .cut 42 [3077]] (by decide +kernel)

def nodeState146 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555500000000, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def group146_0States : List Position := (readCodes 32 0xb71a71971871b61761361a61661261961561161861461061b51a51951851941541b31a31931831b21721710610510410).map (stepNumber 0xffffffffffffffff nodeState146)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group146_0 : verifiedNodes 0xffffffffffffffff target 7 group146_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 24 [], .cut 14 [], .cut 24 [], .cut 14 [], .cut 14 [], .cut 84 [], .cut 54 [], .cut 54 [], .cut 84 [], .cut 19 [], .cut 19 [], .cut 43 [], .cut 31 [], .cut 31 [], .cut 43 [], .cut 18 [], .cut 41 [], .cut 24 [], .cut 13 [], .cut 13 [], .cut 14 [], .cut 2 [], .cut 41 [], .cut 14 [], .cut 13 [], .cut 13 [], .cut 24 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 31 []] (by decide +kernel)

def group146_1States : List Position := (readCodes 26 0xb76776765665565465764664564464763663563463a72972762a62662262962562162462b42742).map (stepNumber 0xffffffffffffffff nodeState146)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group146_1 : verifiedNodes 0xffffffffffffffff target 7 group146_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 14 [], .cut 41 [], .cut 13 [], .cut 19 [], .cut 14 [], .cut 2 [], .cut 41 [], .cut 14 [], .cut 19 [], .cut 40 [], .cut 2 [], .cut 71 [], .cut 82 [], .cut 71 [], .cut 82 [], .cut 20 [], .cut 14 [], .cut 20 [], .cut 14 [], .cut 33 [], .cut 22 [], .cut 33 [], .cut 22 [], .cut 14 [], .cut 80 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound146 : excluded 0xffffffffffffffff target 8 nodeState146 :=
  joinSelected (ps := (group146_0States ++ (group146_1States ++ []))) (codes := (readCodes 216 0x9268641451458231c71c58231451458641c714786400086482300082382300082386400086445661a41641514514541561a415456145145415000415fbb000fbbfbb000fbb41500041549782341741592741541582341549792749545a14514571534d34571514514545a34d14d715000715ba7000ba7ba7000ba7715000715797823795715a2b715715823715797a2b71771541541545afbb45a45a415415715fbb61525a14514500061a21a00014514525a61a25a25a00025a00000000000000000025a00025a2dc82325c25ac3325a25a82325a2dcc332da00000001500014514500061a61a00014514500061a61a000000000000000000000000000000000000000927927000823823000927927000823823000000005000ba7ba7000715715000ba7ba700071571500000070d0e40000e41660001661660001660e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group146_0 (verified_append group146_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group145_1States : List Position := (readCodes 17 0xf51751e51a51651251d51951551151c51451f41e41d41c41f31).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_1 : verifiedNodes 0xffffffffffffffff target 8 group145_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 61 [], .cut 14 [], .cut 72 [], .cut 62 [], .cut 61 [], .cut 61 [], .cut 73 [], .cut 36 [], .cut 61 [], .cut 61 [], .cut 59 [], .cut 14 []] (by decide +kernel)

def nodeState147 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555500000000, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group147_0States : List Position := (readCodes 32 0x361a61661261961561161861461061b51a51951851b41a41941841b31a31931831b21721710a10610210910510110410).map (stepNumber 0xffffffffffffffff nodeState147)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group147_0 : verifiedNodes 0xffffffffffffffff target 7 group147_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 24 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 19 [], .cut 31 [], .cut 84 [], .cut 31 [], .cut 19 [], .cut 31 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 31 [], .cut 43 [], .cut 14 [], .cut 19 [], .cut 24 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 60 [], .cut 19 [], .cut 31 [], .cut 19 []] (by decide +kernel)


end SixInput128114.RootEleven
