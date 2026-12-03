import ElevenBranch20

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound65 : excluded 0xffffffffffffffff target 8 nodeState65 :=
  joinSelected (ps := (group65_0States ++ (group65_1States ++ []))) (codes := (readCodes 184 0x86492682400082314514500082392682300086414514500086661a61a000bab145145000bab61a61a000866145145000bab823823000866927866000866823823000bab92792300045a14514500071534d34500071514514500045a34d14d000715823715000c7aa2b82b000c7a823823000715a2b71500071586671500045abab45a00045a86645a000715bab71500015614514500070d61a70d00070d14514500015661a15500070d82370d000a7ac33833000a7a82382300070dc3370d00070d86670d00025ac7625a00025a86625a00070dc7670d00070dba7705000156715705000156ba715600070d71570d000064145145000023926023000023145145000064926063000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group65_0 (verified_append group65_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group59_5States : List Position := (readCodes 22 0xc43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61e61d61c61f51).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_5 : verifiedNodes 0xffffffffffffffff target 8 group59_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 2 [], .cut 35 [2117], .cut 2 [], .cut 97 [2117], .cut 14 [], .cut 42 [69], .cut 2 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 2 [], .cut 25 [2117], .cut 2 [], .cut 81 [2117], .cut 14 []] (by decide +kernel)

def nodeState66 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group66_0States : List Position := (readCodes 32 0xb54754a73973b53753b43643752652552452b51751351651551851451051b50750350a50650250950550150850450050).map (stepNumber 0xffffffffffffffff nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_0 : verifiedNodes 0xffffffffffffffff target 7 group66_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 28 [], .cut 26 [], .cut 18 [], .cut 18 [], .cut 27 [], .cut 27 [], .cut 82 [], .cut 27 [], .cut 14 [], .cut 14 [], .cut 82 [], .cut 85 [], .cut 28 [], .cut 82 [], .cut 18 [], .cut 82 [], .cut 14 [], .cut 14 [], .cut 82 [], .cut 15 [], .cut 82 [], .cut 82 [], .cut 13 [], .cut 82 [], .cut 20 [], .cut 20 [], .cut 20 [], .cut 82 [], .cut 85 [], .cut 82 [], .cut 82 []] (by decide +kernel)

def group66_1States : List Position := (readCodes 2 0xb64864).map (stepNumber 0xffffffffffffffff nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_1 : verifiedNodes 0xffffffffffffffff target 7 group66_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 21 []] (by decide +kernel)

def nodeState67 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def group67_0States : List Position := (readCodes 4 0x75074254370).map (stepNumber 0xffffffffffffffff nodeState67)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group67_0 : verifiedNodes 0xffffffffffffffff target 6 group67_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 65 [], .cut 83 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound67 : excluded 0xffffffffffffffff target 7 nodeState67 :=
  joinSelected (ps := (group67_0States ++ [])) (codes := (readCodes 37 0x14586682382300061a61c61a69a866bab86600061abab61abac823000823b2b86645a45aa6615670d70d1560660a30a3866000005005456)) (by decide) (by decide) (by decide +kernel) (verified_append group67_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group66_2States : List Position := (readCodes 13 0xb75a75975875b65a65665265965865465065a74).map (stepNumber 0xffffffffffffffff nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_2 : verifiedNodes 0xffffffffffffffff target 7 group66_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 83 [], .cut 82 [], .cut 33 [], .cut 22 [], .cut 14 [], .cut 82 [], .cut 22 [], .cut 33 [], .cut 85 [], .cut 82 [], .cut 85 [], .cut 82 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound66 : excluded 0xffffffffffffffff target 8 nodeState66 :=
  joinSelected (ps := (group66_0States ++ (group66_1States ++ ([nodeState67] ++ (group66_2States ++ []))))) (codes := (readCodes 132 0x8641451458231c71c58231451458641c714700014514500034d34d00014514500034d34d00082382300000000000082382300000000086661a61a00014514500061a61a866145145000823823866927866866823823000927923000000bab45a14514500034d34d00014514545a34d34d4dc82345c45aa2b45a45a82345a4dca2b4da00000071500086686645a00045a70d00070d15600015615600015670d00070d0000000000a30000a30a30000a3000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group66_0 (verified_append group66_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState67] from ⟨nodeBound67, True.intro⟩) (verified_append group66_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group59_6States : List Position := (readCodes 9 0xe63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_6 : verifiedNodes 0xffffffffffffffff target 8 group59_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 98 [2117], .cut 14 [], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 99 [2117], .cut 87 [2117], .cut 100 [2117]] (by decide +kernel)

def nodeState68 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group68_0States : List Position := (readCodes 32 0x765665565465774574764664564464963563762662562462761661561461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffffffffff nodeState68)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group68_0 : verifiedNodes 0xffffffffffffffff target 7 group68_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 82 [], .cut 34 [], .cut 84 [], .cut 14 [], .cut 84 [], .cut 84 [], .cut 28 [], .cut 84 [], .cut 34 [], .cut 82 [], .cut 34 [], .cut 82 [], .cut 14 [], .cut 28 [], .cut 82 [], .cut 82 [], .cut 13 [], .cut 15 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 20 [], .cut 82 [], .cut 20 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 33 [], .cut 22 [], .cut 33 [], .cut 22 []] (by decide +kernel)


end SixInput128114.RootEleven
