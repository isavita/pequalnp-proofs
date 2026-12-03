import ElevenBranch48

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group147_1States : List Position := (readCodes 15 0x464773573763663563463772a72972572b71771b61761).map (stepNumber 0xffffffffffffffff nodeState147)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group147_1 : verifiedNodes 0xffffffffffffffff target 7 group147_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 19 [], .cut 84 [], .cut 58 [], .cut 84 [], .cut 31 [], .cut 19 [], .cut 31 [], .cut 13 []] (by decide +kernel)

def nodeState148 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 6872316418269843215, 1085102592571150095, 6148914689804861440, 1)

def group148_0States : List Position := (readCodes 6 0x375075371271171071).map (stepNumber 0xffffffffffffffff nodeState148)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group148_0 : verifiedNodes 0xffffffffffffffff target 6 group148_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [], .cut 19 [], .cut 41 [], .cut 19 [], .cut 43 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound148 : excluded 0xffffffffffffffff target 7 nodeState148 :=
  joinSelected (ps := (group148_0States ++ [])) (codes := (readCodes 33 0x71e61a61a71e00082382300061a61c61a69a00561a71e61a71e71545a45a71515625a25a1560000000000001660a3905905)) (by decide) (by decide) (by decide +kernel) (verified_append group148_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group147_2States : List Position := (readCodes 8 0xb76776765665565465764664).map (stepNumber 0xffffffffffffffff nodeState147)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group147_2 : verifiedNodes 0xffffffffffffffff target 7 group147_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 31 [], .cut 19 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound147 : excluded 0xffffffffffffffff target 8 nodeState147 :=
  joinSelected (ps := (group147_0States ++ (group147_1States ++ ([nodeState148] ++ (group147_2States ++ []))))) (codes := (readCodes 186 0xd3686461a61a82369c61c82361a61a86469c69a86400086482300082382300082386400086445661a41600571e00500561a00545671e455005000005bab000babbab000bab00500000508782300700592700500582300508792708545a00041a71561a71571500071545a61a716715000715ba7000ba7ba7000ba7715000715797823795715a2b715715823715797a2b71771500500545a20d00d45a00500571520d20515600015600061a61a000000155000000145000000000000000000000000000000000000000823823000864864000823823000864864000005005000415415000005005000415415000ba7ba7000715715000ba7ba700071571500000070d0e40000e40000000000000000000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group147_0 (verified_append group147_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState148] from ⟨nodeBound148, True.intro⟩) (verified_append group147_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group145_2States : List Position := (readCodes 4 0xc32f61e61d61).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_2 : verifiedNodes 0xffffffffffffffff target 8 group145_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [], .cut 51 [], .cut 81 [3077], .cut 14 []] (by decide +kernel)

def nodeState149 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555500000000, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group149_0States : List Position := (readCodes 25 0x463b43743a72972762a62662262962562162462b42742b32632741641541441740640540440).map (stepNumber 0xffffffffffffffff nodeState149)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group149_0 : verifiedNodes 0xffffffffffffffff target 7 group149_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 24 [], .cut 14 [], .cut 24 [], .cut 2 [], .cut 19 [], .cut 54 [], .cut 19 [], .cut 84 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 26 [], .cut 27 [], .cut 27 [], .cut 14 [], .cut 85 [], .cut 26 [], .cut 14 [], .cut 27 [], .cut 54 [], .cut 65 [], .cut 84 [], .cut 84 [], .cut 20 []] (by decide +kernel)

def nodeState150 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 6872316418269843215, 1085102592571150095, 6148914689804861440, 1)

def group150_0States : List Position := (readCodes 18 0xb64864b63663863463063b53853a43643243943443b62662862462).map (stepNumber 0xffffffffffffffff nodeState150)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group150_0 : verifiedNodes 0xffffffffffffffff target 6 group150_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 14 [], .cut 26 [], .cut 14 [], .cut 54 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 18 [], .cut 26 [], .cut 18 [], .cut 26 [], .cut 18 [], .cut 14 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound150 : excluded 0xffffffffffffffff target 7 nodeState150 :=
  joinSelected (ps := (group150_0States ++ [])) (codes := (readCodes 108 0x14500500561a45641661a0050051454560450000050058230870078230050050000870858641451458231c71c58231451458641c7147000005005bab00020dbab005005000000000000145145bab34d34dbab14514500034d34dbab823823000000000000823823bab000b2b00000500545a00045a45a00500500000020570d00500525a41501525a00500570d4154051660050050a38660a30a3005005166866805)) (by decide) (by decide) (by decide +kernel) (verified_append group150_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group149_1States : List Position := (readCodes 32 0x565465b74a74974874b64764364a64664264964564164864464064b54a54654254954854454054763a63663263963563).map (stepNumber 0xffffffffffffffff nodeState149)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group149_1 : verifiedNodes 0xffffffffffffffff target 7 group149_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 82 [], .cut 20 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 54 [], .cut 43 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 24 [], .cut 27 [], .cut 27 [], .cut 14 [], .cut 85 [], .cut 54 [], .cut 14 [], .cut 34 [], .cut 27 [], .cut 24 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 31 [], .cut 33 [], .cut 22 []] (by decide +kernel)


end SixInput128114.RootEleven
