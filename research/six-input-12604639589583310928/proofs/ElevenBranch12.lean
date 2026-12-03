import ElevenBranch11

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group41_2States : List Position := (readCodes 3 0xb75a75975).map (stepNumber 0xffffffffffffffff nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_2 : verifiedNodes 0xffffffffffffffff target 7 group41_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound41 : excluded 0xffffffffffffffff target 8 nodeState41 :=
  joinSelected (ps := (group41_0States ++ (group41_1States ++ ([nodeState42] ++ (group41_2States ++ []))))) (codes := (readCodes 216 0x8641451458231c71c58231451458641c714700014514500092692600014514500092692600082382300092792700082382300092792745661a41641514514541561a415456145145497823417415927415415823415497927495000000c7645a14514571534d34571514514545a34d14d797823795715a2b715715823715797a2b717ba7000ba7715000715715000715ba7000ba771541541545a00045a45a41541571500061525a14514500061a21a00014514525a61a25a2dc82325c25ac3325a25a82325a2dcc332da00000000025a00025a25a00025a00000000000000001500014514500061a61a00014514500061a61a000927927000823823000927927000823823000000000000000000000000000000000000000000005000ba7ba7000715715000ba7ba700071571500000070d0a30000a30000000000000000000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group41_0 (verified_append group41_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState42] from ⟨nodeBound42, True.intro⟩) (verified_append group41_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group36_2States : List Position := (readCodes 17 0xf51e51d51c51f41b41741341e41641d41541c41841441041f31).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_2 : verifiedNodes 0xffffffffffffffff target 8 group36_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 73 [], .cut 36 [], .cut 37 [], .cut 37 [], .cut 17 [], .cut 18 [], .cut 37 [], .cut 18 [], .cut 72 [], .cut 62 [], .cut 37 [], .cut 37 [], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 []] (by decide +kernel)

def nodeState43 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group43_0States : List Position := (readCodes 11 0x841b31a31931831b21721710610510410).map (stepNumber 0xffffffffffffffff nodeState43)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group43_0 : verifiedNodes 0xffffffffffffffff target 7 group43_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 24 [], .cut 4 [], .cut 24 [], .cut 2 [], .cut 2 [], .cut 65 [], .cut 82 [], .cut 82 [], .cut 65 [], .cut 20 []] (by decide +kernel)

def nodeState44 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0xf0f5f5f0f0f5f5f, 0x3333333333333333, 0x5555555555555555], 1085190897098776415, 93823560602965, 1085102592571150095, 1)

def group44_0States : List Position := (readCodes 8 0x354254154054341041350050).map (stepNumber 0xffffffffffffffff nodeState44)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group44_0 : verifiedNodes 0xffffffffffffffff target 6 group44_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 18 [], .cut 2 [], .cut 19 [], .cut 16 [], .cut 18 [], .cut 19 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound44 : excluded 0xffffffffffffffff target 7 nodeState44 :=
  joinSelected (ps := (group44_0States ++ [])) (codes := (readCodes 82 0x61a61c61a69a14514561a71e823d37823d3761ad3661ad3682392782392700000000000061a005005045007005005085415bab41a71571571679571571571771545a45a715ba7715715ba700500d00520515621a1551551581561561d670d70d25a15600015615600000525a00540505a7151567150000a30a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group44_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group43_1States : List Position := (readCodes 32 0x965865b54754753653553453772a72972572b71771b61a61961861b51751351a51651251951551151851451051b41a41).map (stepNumber 0xffffffffffffffff nodeState43)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group43_1 : verifiedNodes 0xffffffffffffffff target 7 group43_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 20 [], .cut 2 [], .cut 41 [], .cut 2 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 41 [], .cut 18 [], .cut 19 [], .cut 19 [], .cut 37 [4], .cut 33 [], .cut 22 [], .cut 22 [], .cut 33 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 51 [1060], .cut 2 [], .cut 13 [], .cut 84 [], .cut 58 [], .cut 84 [], .cut 58 [], .cut 80 [], .cut 80 [], .cut 43 [], .cut 31 []] (by decide +kernel)

def group43_2States : List Position := (readCodes 6 0xb75a75975875b65a65).map (stepNumber 0xffffffffffffffff nodeState43)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group43_2 : verifiedNodes 0xffffffffffffffff target 7 group43_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 43 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound43 : excluded 0xffffffffffffffff target 8 nodeState43 :=
  joinSelected (ps := (group43_0States ++ ([nodeState44] ++ (group43_1States ++ (group43_2States ++ []))))) (codes := (readCodes 186 0x86461a61a82369c61c82361a61a86469c69a00061a61a000d36d3600061a61a000d36d3600082382300092792700082382300092792745661a41600571e00500561a00545671e45508782300700592700500582300508792708500000086645ad3641a71561a715715d3671545a61a716797823795715a2b715715823715797a2b717ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20515600015600061a61a000000155000000145000823823000864864000823823000864864000000000000000000000000000000000000000005005000415415000005005000415415000ba7ba7000715715000ba7ba700071571500000070d0e40000e40a30000a30a30000a30e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group43_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState44] from ⟨nodeBound44, True.intro⟩) (verified_append group43_1 (verified_append group43_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group36_3States : List Position := (readCodes 1 0xd61).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_3 : verifiedNodes 0xffffffffffffffff target 8 group36_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [1093]] (by decide +kernel)


end SixInput128114.RootEleven
