import ElevenBranch43

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group123_1States : List Position := (readCodes 32 0xc42f32e32d32c32f61761e61a61d61961561f60b60760f50b50750350e50a50d50950550150c50850f40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_1 : verifiedNodes 0xffffffffffffffff target 8 group123_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 89 [], .cut 89 [], .cut 60 [], .cut 12 [], .cut 89 [], .cut 45 [], .cut 60 [], .cut 114 [], .cut 89 [], .cut 47 [], .cut 55 [], .cut 115 [], .cut 60 [], .cut 116 [], .cut 89 [], .cut 45 [], .cut 68 [], .cut 61 [], .cut 61 [], .cut 61 [], .cut 55 [], .cut 51 [], .cut 55 [], .cut 112 [], .cut 4 [], .cut 61 [], .cut 61 [], .cut 2 [], .cut 35 [5], .cut 2 [], .cut 97 [5], .cut 2 []] (by decide +kernel)

def group123_2States : List Position := (readCodes 12 0xc43f62e62d62c62f52e52d52c52f42e42d42).map (stepNumber 0xffffffffffffffff nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_2 : verifiedNodes 0xffffffffffffffff target 8 group123_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [5], .cut 2 [], .cut 67 [5], .cut 2 [], .cut 55 [], .cut 2 [], .cut 68 [], .cut 2 [], .cut 51 [], .cut 2 [], .cut 81 [5], .cut 117 [5]] (by decide +kernel)

def nodeState135 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group135_0States : List Position := (readCodes 32 0x965865465065b54754a73973b53753b43643752652552452751651551451b50750350a50650250950550150850450050).map (stepNumber 0xffffffffffffffff nodeState135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group135_0 : verifiedNodes 0xffffffffffffffff target 7 group135_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 28 [], .cut 54 [], .cut 27 [], .cut 54 [], .cut 27 [], .cut 34 [], .cut 28 [], .cut 27 [], .cut 85 [], .cut 54 [], .cut 54 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 80 [], .cut 19 [], .cut 54 [], .cut 19 [], .cut 84 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 54 [], .cut 54 [], .cut 84 [], .cut 84 [], .cut 68 [], .cut 54 [], .cut 43 [], .cut 31 []] (by decide +kernel)

def group135_1States : List Position := (readCodes 8 0xb75a75975875b65a65665265).map (stepNumber 0xffffffffffffffff nodeState135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group135_1 : verifiedNodes 0xffffffffffffffff target 7 group135_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 54 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound135 : excluded 0xffffffffffffffff target 8 nodeState135 :=
  joinSelected (ps := (group135_0States ++ (group135_1States ++ []))) (codes := (readCodes 132 0x864926824823bb0823823926823864bb0863000926926000b2eb2e000926926000b2eb2e000823823000000000000823823000000000456e3a456005926005005e3a00545692645608782300700592700500582300508792708500000020d45a92645a000b2eb2e00092692645ab2e45a4dc82345c45aa2b45a45a82345a4dca2b4da00000071500000500545a00045a70d00070d15600015615600015670d00070d36e00036e0e40000e40e40000e436e00036e000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group135_0 (verified_append group135_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group123_3States : List Position := (readCodes 9 0xe63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_3 : verifiedNodes 0xffffffffffffffff target 8 group123_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 98 [5], .cut 118 [5], .cut 68 [], .cut 55 [], .cut 55 [], .cut 68 [], .cut 99 [5], .cut 51 [], .cut 100 [5]] (by decide +kernel)

def nodeState136 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group136_0States : List Position := (readCodes 32 0x774574764664564464963563762662562462761a61661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffffffffff nodeState136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group136_0 : verifiedNodes 0xffffffffffffffff target 7 group136_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 28 [], .cut 34 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 26 [], .cut 84 [], .cut 26 [], .cut 34 [], .cut 31 [], .cut 34 [], .cut 28 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 31 [], .cut 31 [], .cut 84 [], .cut 84 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 31 [], .cut 84 [], .cut 84 [], .cut 31 [], .cut 84 [], .cut 31 []] (by decide +kernel)

def group136_1States : List Position := (readCodes 8 0xb76776675475765665565465).map (stepNumber 0xffffffffffffffff nodeState136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group136_1 : verifiedNodes 0xffffffffffffffff target 7 group136_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 84 [], .cut 43 [], .cut 31 [], .cut 31 [], .cut 84 [], .cut 84 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound136 : excluded 0xffffffffffffffff target 8 nodeState136 :=
  joinSelected (ps := (group136_0States ++ (group136_1States ++ []))) (codes := (readCodes 102 0xb2e864926824823000823823926823864000863823000823a2b000a2ba2b000a2b82300082345600045600592600500500000545692645600500000520d00020d20d00020d00500000508782300700592700500582300508792708500000071515600015670d00070d70d00070d1560001560e40000e40000000000000000000e40000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group136_0 (verified_append group136_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group123_4States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_4 : verifiedNodes 0xffffffffffffffff target 8 group123_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [], .cut 55 [], .cut 55 [], .cut 68 [], .cut 39 [5], .cut 51 [], .cut 51 []] (by decide +kernel)

def nodeState137 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)


end SixInput128114.RootEleven
