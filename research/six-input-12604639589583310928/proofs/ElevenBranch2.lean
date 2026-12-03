import ElevenBranch1

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState9 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group9_0States : List Position := (readCodes 11 0xa53653253953453a51651951451650450).map (stepNumber 0xffffffffffffffff nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffffffffffffff target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 41 [], .cut 42 [3141, 35], .cut 41 [], .cut 40 [], .cut 41 [], .cut 29 [], .cut 29 [], .cut 16 [], .cut 29 []] (by decide +kernel)

def nodeState10 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050505055555, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5050505050505050], 361700864190403925, 1085102592571211775, 6148914691236517205, 0)

def group10_0States : List Position := (readCodes 2 0x132131).map (stepNumber 0xffffffffffffffff nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffffffffffffff target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 15 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffffffffffffff target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ [])) (codes := (readCodes 25 0x508500500700504500561a61c61a61a69a41671541a00071521a21a00025ad150a361ad15)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group9_1States : List Position := (readCodes 5 0xb65765a63663963).map (stepNumber 0xffffffffffffffff nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xffffffffffffffff target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 40 [], .cut 29 [], .cut 13 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffffffffffffff target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ [])))) (codes := (readCodes 99 0x4586461a61a82369c61c82361a61a86469c69a82300500592708708592700500582308700745661a41600000041600061a61a4560004564560050050000000000000050054560004154d88234584569274564568234564d89274d645a00500571520d20571500500545a20d00d25a00500500000040500000500525a00025a0a3005005d15000805d150050050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def nodeState11 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group11_0States : List Position := (readCodes 8 0x274074364264164064261161).map (stepNumber 0xffffffffffffffff nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffffffffffffff target 6 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 2 [], .cut 41 [], .cut 29 [], .cut 29 [], .cut 31 [], .cut 31 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffffffffffffff target 7 nodeState11 :=
  joinSelected (ps := (group11_0States ++ [])) (codes := (readCodes 34 0x14561a61c61a69a82392792782361a00061a00000000000000082392782392700545a71571545a25a00000025a0a3d15d150a3)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group2_5States : List Position := (readCodes 8 0xf54b54e54a54d54954c54854).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_5 : verifiedNodes 0xffffffffffffffff target 7 group2_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 32 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 43 [], .cut 32 []] (by decide +kernel)

def nodeState12 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050505055555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 361700864190403925, 1085102592571211775, 6148914691236517205, 0)

def group12_0States : List Position := (readCodes 29 0xb63763b53a53953853b43a43943843732a32632232932532132432731a31631931531131431730630530430).map (stepNumber 0xffffffffffffffff nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffffffffffffffff target 6 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 20 [], .cut 19 [], .cut 20 [], .cut 41 [], .cut 20 [], .cut 20 [], .cut 31 [], .cut 41 [], .cut 31 [], .cut 20 [], .cut 26 [], .cut 34 [], .cut 34 [], .cut 31 [], .cut 26 [], .cut 26 [], .cut 31 [], .cut 34 [], .cut 29 [], .cut 16 [], .cut 41 [], .cut 29 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffffffffffffff target 7 nodeState12 :=
  joinSelected (ps := (group12_0States ++ [])) (codes := (readCodes 75 0x86471e71e8237a072082371e71e8647a079e00000014500082382300086486400082382300086486400000500500045641500000500500045645671500071500000000000000000071500071515600070d00000070d000000000156000156d150009050a30009050a30000a3d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def nodeState13 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050505055555, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5555555555555555], 361700864190403925, 1085102592571211775, 6148914691236517205, 0)

def group13_0States : List Position := (readCodes 9 0x375175353243043232132231131).map (stepNumber 0xffffffffffffffff nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xffffffffffffffff target 6 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 2 [], .cut 15 [], .cut 11 [1091], .cut 13 [], .cut 41 [], .cut 29 [], .cut 40 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffffffffffffffff target 7 nodeState13 :=
  joinSelected (ps := (group13_0States ++ [])) (codes := (readCodes 29 0x71e72071e79e00071e00014582386482386400000500000500071500000071525a00000025ad150a30a3d15)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
