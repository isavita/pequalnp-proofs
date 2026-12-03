import ElevenBranch41

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group124_2States : List Position := (readCodes 30 0xc32f61e61d61c61f51e51d51c51f41741e41641d41541c41441f31e31d31c31f21e21d21c21f60e60d60c60f50).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_2 : verifiedNodes 0xffffffffffffffff target 7 group124_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 60 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 2 [], .cut 35 [5, 1120], .cut 2 [], .cut 97 [5, 1120], .cut 14 [], .cut 42 [5, 3168], .cut 2 [], .cut 14 [], .cut 2 [], .cut 2 [], .cut 19 [], .cut 42 [5, 3168], .cut 2 [], .cut 2 [], .cut 19 [], .cut 70 [4, 1120], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 2 [], .cut 51 [1060], .cut 2 [], .cut 81 [5, 1120], .cut 14 []] (by decide +kernel)

def nodeState128 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group128_0States : List Position := (readCodes 8 0x265065354254154054342042).map (stepNumber 0xffffffffffffffff nodeState128)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group128_0 : verifiedNodes 0xffffffffffffffff target 6 group128_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 34 [], .cut 26 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound128 : excluded 0xffffffffffffffff target 7 nodeState128 :=
  joinSelected (ps := (group128_0States ++ [])) (codes := (readCodes 57 0x61a61c61a69a61ab2e61ab2e82300082300014514561a92682392782392700000000000061a00500504500700500508520d45641a41a92645a45c45a45a4da71500045a45a00000545a70d15615670d36e0a30a336e)) (by decide) (by decide) (by decide +kernel) (verified_append group128_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_3States : List Position := (readCodes 5 0x542c42442f32e32).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_3 : verifiedNodes 0xffffffffffffffff target 7 group124_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 98 [5, 1120], .cut 14 [], .cut 26 [], .cut 113 [4, 1120], .cut 27 []] (by decide +kernel)

def nodeState129 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0xfff0fff5fff5fff, 0x3333333333333333, 0x5555555555555555], 1152657619131785215, 71777214294589695, 1085102593918590815, 1)

def group129_0States : List Position := (readCodes 5 0x265065354353342).map (stepNumber 0xffffffffffffffff nodeState129)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group129_0 : verifiedNodes 0xffffffffffffffff target 6 group129_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 104 [], .cut 26 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound129 : excluded 0xffffffffffffffff target 7 nodeState129 :=
  joinSelected (ps := (group129_0States ++ [])) (codes := (readCodes 50 0x61a61c61a69a61ab2e61ab2e82300082300014514561a92682392782392700061a00500504500700500508500045641a71571545a795715715717ba700071535e70d70d35e36e0a30a336e)) (by decide) (by decide) (by decide +kernel) (verified_append group129_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_4States : List Position := (readCodes 3 0x742e42642).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_4 : verifiedNodes 0xffffffffffffffff target 7 group124_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 98 [5, 1120], .cut 27 []] (by decide +kernel)

def nodeState130 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf000f005f005f00, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5555555555555555], 1080880404837195520, 71777214294589695, 1085102593918590815, 3)

def group130_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffffffffff nodeState130)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group130_0 : verifiedNodes 0xffffffffffffffff target 6 group130_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound130 : excluded 0xffffffffffffffff target 7 nodeState130 :=
  joinSelected (ps := (group130_0States ++ [])) (codes := (readCodes 51 0x61a61c61a69a14514561a92682392782392761a00500504500700500508545661a92661a926a2b823a2b82300020d00520d00592661a92661a823a2b823b2771515670d70d1560a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group130_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_5States : List Position := (readCodes 7 0xe62d62c62f52e52d52c52).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_5 : verifiedNodes 0xffffffffffffffff target 7 group124_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 99 [5, 1120], .cut 51 [1060], .cut 100 [5, 1120]] (by decide +kernel)

def nodeState131 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group131_0States : List Position := (readCodes 6 0x174364264164064373).map (stepNumber 0xffffffffffffffff nodeState131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group131_0 : verifiedNodes 0xffffffffffffffff target 6 group131_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 34 [], .cut 84 [], .cut 84 [], .cut 34 [], .cut 34 [1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound131 : excluded 0xffffffffffffffff target 7 nodeState131 :=
  joinSelected (ps := (group131_0States ++ [])) (codes := (readCodes 43 0x61a824823823863823a2ba2b82314514500092600000000000082392782392700000500504500520d20d00500700500508545671515670d70d1560a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group131_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_6States : List Position := (readCodes 11 0xe63d63c63863f53e53d53c53f43b43743).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_6 : verifiedNodes 0xffffffffffffffff target 7 group124_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 16 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 39 [5, 1120], .cut 14 [], .cut 88 [1093], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
