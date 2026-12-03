import ElevenBranch49

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group149_2States : List Position := (readCodes 4 0xb76776765665).map (stepNumber 0xffffffffffffffff nodeState149)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group149_2 : verifiedNodes 0xffffffffffffffff target 7 group149_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 22 [], .cut 14 [], .cut 54 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound149 : excluded 0xffffffffffffffff target 8 nodeState149 :=
  joinSelected (ps := (group149_0States ++ ([nodeState150] ++ (group149_1States ++ (group149_2States ++ []))))) (codes := (readCodes 171 0x9268641451458231c71c58231451458641c714786400086482300082382300082386400086400014514500034d34d00014514500034d34d00000000000000000000000000000000000000082382300000000000082382300000000045661a41600514500500561a00545614504500500000500000000000000000000500000508782300700592700500582300508792708500000020d45a14514500034d34d00014514545a34d34d45a00045a00000000000000000045a00045a4dc82345c45aa2b45a45a82345a4dca2b4da00000071500000500545a00045a70d00070d15600015615600015670d00070d36e00036e0e40000e40e40000e436e00036e)) (by decide) (by decide) (by decide +kernel) (verified_append group149_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState150] from ⟨nodeBound150, True.intro⟩) (verified_append group149_1 (verified_append group149_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group145_3States : List Position := (readCodes 17 0xe62d62c62f52752e52652d52552c52452f42e42d42c42f32e32).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_3 : verifiedNodes 0xffffffffffffffff target 8 group145_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 14 [], .cut 65 [], .cut 14 [], .cut 14 [], .cut 65 [], .cut 3 [], .cut 14 [], .cut 7 [], .cut 65 [], .cut 3 [], .cut 65 [], .cut 111 [], .cut 14 [], .cut 65 [], .cut 51 [], .cut 65 []] (by decide +kernel)

def nodeState151 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555500000000, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group151_0States : List Position := (readCodes 19 0x463753653553453952552751651551451750a50650250950550150450).map (stepNumber 0xffffffffffffffff nodeState151)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group151_0 : verifiedNodes 0xffffffffffffffff target 7 group151_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 24 [], .cut 31 [], .cut 84 [], .cut 84 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 31 [], .cut 84 [], .cut 84 [], .cut 31 [], .cut 82 []] (by decide +kernel)

def nodeState152 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 6872316418269843215, 1085102592571150095, 6148914689804861440, 1)

def group152_0States : List Position := (readCodes 10 0x176375275175075374074363372072).map (stepNumber 0xffffffffffffffff nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_0 : verifiedNodes 0xffffffffffffffff target 6 group152_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 34 [3139], .cut 31 [], .cut 43 [], .cut 79 [], .cut 34 [], .cut 84 [], .cut 34 [], .cut 84 [], .cut 34 [1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound152 : excluded 0xffffffffffffffff target 7 nodeState152 :=
  joinSelected (ps := (group152_0States ++ [])) (codes := (readCodes 38 0x14592600014500000000000034d0008238230001451c5145147823a2ba2b823005000145bab14500045a45a00070d25a25a70d1660a3905905)) (by decide) (by decide) (by decide +kernel) (verified_append group152_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group151_1States : List Position := (readCodes 28 0xb76776b75775b65765365a65665265965565165865465065764664564464754654554454773573763663).map (stepNumber 0xffffffffffffffff nodeState151)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group151_1 : verifiedNodes 0xffffffffffffffff target 7 group151_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 31 [], .cut 84 [], .cut 31 [], .cut 43 [], .cut 84 [], .cut 43 [], .cut 31 [], .cut 43 [], .cut 79 [], .cut 43 [], .cut 79 [], .cut 34 [], .cut 34 [], .cut 24 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 34 [], .cut 34 [], .cut 31 [], .cut 26 [], .cut 26 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 31 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound151 : excluded 0xffffffffffffffff target 8 nodeState151 :=
  joinSelected (ps := (group151_0States ++ ([nodeState152] ++ (group151_1States ++ [])))) (codes := (readCodes 129 0x92600000034d0000000000000000000000000000000000008641451458231c71c58231451458641c7147864000864823000823823000823864000864823000823a2b000a2ba2b000a2b823000823456000416005145005005000005456145045005000005bab000babbab000bab00500000500500000520d00020d20d00020d00500000508782300700592700500582300508792708500000071515600015670d00070d70d00070d1560001560e40000e40000000000000000000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group151_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState152] from ⟨nodeBound152, True.intro⟩) (verified_append group151_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group145_4States : List Position := (readCodes 6 0xc53453f43e43d43c43).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_4 : verifiedNodes 0xffffffffffffffff target 8 group145_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 12 [], .cut 14 []] (by decide +kernel)

def nodeState153 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 6872316418269843215, 1085102592571150095, 6148914689804861440, 1)

def group153_0States : List Position := (readCodes 28 0xe53d53c53853f62762e62662d62562c62462f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffffffffff nodeState153)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group153_0 : verifiedNodes 0xffffffffffffffff target 7 group153_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [], .cut 14 [], .cut 18 [], .cut 18 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 19 [], .cut 14 [], .cut 2 [], .cut 14 [], .cut 19 [], .cut 14 [], .cut 26 [], .cut 14 [], .cut 27 [], .cut 14 [], .cut 26 [], .cut 14 [], .cut 27 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
