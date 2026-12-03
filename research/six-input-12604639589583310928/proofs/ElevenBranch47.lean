import ElevenBranch46

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group139_5States : List Position := (readCodes 32 0xb54e54a54d54954c54854f63e63a63d63963c63f53e53d53c53f43b43743f62e62d62c62f52e52d52c52f42742e42642).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_5 : verifiedNodes 0xffffffffffffffff target 7 group139_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 84 [], .cut 27 [], .cut 69 [], .cut 43 [], .cut 14 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 69 [], .cut 43 [], .cut 43 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 43 []] (by decide +kernel)

def group139_6States : List Position := (readCodes 13 0xf65e65d65c65f64b64e64a64d64964c64864f54).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_6 : verifiedNodes 0xffffffffffffffff target 7 group139_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 20 [], .cut 14 [], .cut 18 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 12 [], .cut 69 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound139 : excluded 0xffffffffffffffff target 8 nodeState139 :=
  joinSelected (ps := (group139_0States ++ ([nodeState140] ++ (group139_1States ++ ([nodeState141] ++ (group139_2States ++ (group139_3States ++ ([nodeState142] ++ (group139_4States ++ ([nodeState143] ++ (group139_5States ++ (group139_6States ++ [])))))))))))) (codes := (readCodes 324 0x86461a61a00082369c61c00082361a61a00086469c69a00000061a61a00000092692600000061a14500000092614500000082382300000092792700000082382300000092792700045661a41600000092641600000061a61a0004569264560004d88234580004569274560004568234560004d89274d600000000000500045a92641a00071561a71500071592671500045a61a45a000797823795000715a2b715000715823715000797a2b71700071500071500045a00045a00045a00045a00071500071500071545671500045a00045a00045a45645600071500071500015692615600070d61a70d00070d92670d00015661a15600078f82378d00070dc3370d00070d82370d00078fc3370f00070d00070d00015600015600015600015600070d00070d00070d00070d00025a45605600025a00025a00070d45670d00070dba7705000156715705000156ba715600070d71570d0000e461a61a00090592690500090561a9050000e4926e1a000b8f000b8d000905823905000905000905000b8f8239070009050009050000a30000a30000a30000a30009050009050009054569050000a30000a30000a3456456000905000905000b0d715b05000905ba7905000905715905000b0dba790d000d1570dd05000905a7a90500090570d905000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group139_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState140] from ⟨nodeBound140, True.intro⟩) (verified_append group139_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState141] from ⟨nodeBound141, True.intro⟩) (verified_append group139_2 (verified_append group139_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState142] from ⟨nodeBound142, True.intro⟩) (verified_append group139_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState143] from ⟨nodeBound143, True.intro⟩) (verified_append group139_5 (verified_append group139_6 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))))))

def group138_1States : List Position := (readCodes 32 0xc52f42e42d42c42f32e32d32c32f61b61761d60960560f50b50750350e50a50d50950550150c50850f40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group138_1 : verifiedNodes 0xffffffffffffffff target 8 group138_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [], .cut 88 [], .cut 29 [], .cut 12 [], .cut 112 [], .cut 45 [], .cut 29 [], .cut 122 [], .cut 112 [], .cut 47 [], .cut 43 [], .cut 47 [], .cut 29 [], .cut 123 [], .cut 112 [], .cut 45 [], .cut 43 [], .cut 91 [], .cut 91 [], .cut 29 [], .cut 55 [], .cut 51 [], .cut 55 [], .cut 84 [], .cut 19 [], .cut 53 [], .cut 84 [], .cut 2 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 43 []] (by decide +kernel)

def group138_2States : List Position := (readCodes 8 0xc43f62e62d62c62f52e52d52).map (stepNumber 0xffffffffffffffff nodeState138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group138_2 : verifiedNodes 0xffffffffffffffff target 8 group138_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 56 [], .cut 43 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 19 [], .cut 84 []] (by decide +kernel)

def nodeState144 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group144_0States : List Position := (readCodes 32 0x965865465065b54754a73973b53753b43643752652552452751651551451b50750350a50650250950550150850450050).map (stepNumber 0xffffffffffffffff nodeState144)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group144_0 : verifiedNodes 0xffffffffffffffff target 7 group144_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 29 [], .cut 84 [], .cut 27 [], .cut 84 [], .cut 27 [], .cut 29 [], .cut 29 [], .cut 27 [], .cut 85 [], .cut 84 [], .cut 85 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 53 [], .cut 19 [], .cut 53 [], .cut 19 [], .cut 84 [], .cut 14 [], .cut 84 [], .cut 14 [], .cut 29 [1058], .cut 29 [1058], .cut 84 [], .cut 84 [], .cut 43 [], .cut 105 [], .cut 43 [], .cut 14 []] (by decide +kernel)

def group144_1States : List Position := (readCodes 8 0xb75a75975875b65a65665265).map (stepNumber 0xffffffffffffffff nodeState144)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group144_1 : verifiedNodes 0xffffffffffffffff target 7 group144_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 92 [2053], .cut 14 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound144 : excluded 0xffffffffffffffff target 8 nodeState144 :=
  joinSelected (ps := (group144_0States ++ (group144_1States ++ []))) (codes := (readCodes 132 0x864926824823bb0823823926823864bb0863000926926000b2eb2e000926926000b2eb2e000823823000000000000823823000000000456e3a456005926005005e3a00545692645608782300700592700500582300508792708500000020d45a92645a000b2eb2e00092692645ab2e45a4dc82345c45aa2b45a45a82345a4dca2b4da00000071500000500545a00045a70d00070d15600015615600015670d00070db0d000b0d905000905905000905b0d000b0d000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group144_0 (verified_append group144_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))


end SixInput128114.RootEleven
