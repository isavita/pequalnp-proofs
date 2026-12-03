import ElevenBranch12

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState45 : Position := ([0xffffffff, 0xaaaa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 187647121205930, 281470681808895, 6148914691236517205, 2)

def group45_0States : List Position := (readCodes 15 0x841b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffffffffff nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_0 : verifiedNodes 0xffffffffffffffff target 7 group45_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 24 [], .cut 4 [], .cut 24 [], .cut 2 [], .cut 2 [], .cut 65 [], .cut 5 [1093], .cut 2 [], .cut 82 [], .cut 82 [], .cut 65 [], .cut 2 [], .cut 65 [], .cut 20 []] (by decide +kernel)

def nodeState46 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0fffffffff, 0xf0fafaf0f0fafaf, 0x3333333333333333, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)

def group46_0States : List Position := (readCodes 21 0xa63963b53853b43643843443043761561b31631831431a21921b40640840440).map (stepNumber 0xffffffffffffffff nodeState46)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group46_0 : verifiedNodes 0xffffffffffffffff target 6 group46_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 69 [], .cut 28 [], .cut 69 [], .cut 35 [1093, 2085, 1152], .cut 2 [], .cut 41 [], .cut 2 [], .cut 41 [], .cut 37 [2052, 3168], .cut 13 [], .cut 13 [], .cut 29 [], .cut 16 [], .cut 29 [], .cut 28 [], .cut 29 [], .cut 43 [], .cut 43 [], .cut 29 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound46 : excluded 0xffffffffffffffff target 7 nodeState46 :=
  joinSelected (ps := (group46_0States ++ [])) (codes := (readCodes 192 0x86461a61a82369c61c82361a61a86469c69a45661a41600571e00500561a00545671e04508782300700592700500582300508792708586661a61a000d3682600061a61a866d3686600082382386692786686682382300092792700000500586600086686600500500000000045ad3641a71561a715715d3671545a61a716797823795715a2b715715823715797a2b71771500500545a20d00d45a00500571520d205ba7866866715a6e715715866715ba7a6ea6625a00021a70d61a70d70d00070d25a61a25a78f82378d70dc3370d70d82370d78fc3370f70d00500525a41501525a00500570d41540500086686670d00070d70d86670d000000c6670dba7705000715705000ba7ba770d71570d0000050050a30000a30a3005005000000805)) (by decide) (by decide) (by decide +kernel) (verified_append group46_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group45_1States : List Position := (readCodes 1 0x541).map (stepNumber 0xffffffffffffffff nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_1 : verifiedNodes 0xffffffffffffffff target 7 group45_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 []] (by decide +kernel)

def nodeState47 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0xf0fafaf0f0fafaf, 0x3333333333333333, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)

def group47_0States : List Position := (readCodes 8 0x354254154054341041350050).map (stepNumber 0xffffffffffffffff nodeState47)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group47_0 : verifiedNodes 0xffffffffffffffff target 6 group47_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 18 [], .cut 2 [], .cut 19 [], .cut 29 [], .cut 18 [], .cut 28 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound47 : excluded 0xffffffffffffffff target 7 nodeState47 :=
  joinSelected (ps := (group47_0States ++ [])) (codes := (readCodes 82 0x61a61c61a69a61a71e14514582392782392761ad3661ad3682392782392700000000000061a71e61a71e82392782392700586641a71571571679571571571771545a45a715ba7715715ba771545a45a71521a70d70d25a78d70d70d70f70d15625a70d00070d70d00070d25a25a70d705705ba770d0000a30a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group47_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group45_2States : List Position := (readCodes 13 0xa51651251951551151851451051b41741341a41).map (stepNumber 0xffffffffffffffff nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_2 : verifiedNodes 0xffffffffffffffff target 7 group45_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 14 [], .cut 2 [], .cut 20 [], .cut 29 [], .cut 29 [], .cut 2 [], .cut 18 [], .cut 2 [], .cut 18 [], .cut 18 [], .cut 29 [], .cut 18 []] (by decide +kernel)

def nodeState48 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0505ffff5555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 1085091558547477845, 187647121205930, 1085102596613472255, 3)

def group48_0States : List Position := (readCodes 32 0xa63963863b53a53953853b43a43943843732632532432b61861a41941b31731331631531831431a21921730630530430).map (stepNumber 0xffffffffffffffff nodeState48)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group48_0 : verifiedNodes 0xffffffffffffffff target 6 group48_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 20 [], .cut 29 [], .cut 20 [], .cut 35 [2052, 1126, 3073], .cut 2 [], .cut 41 [], .cut 2 [], .cut 18 [], .cut 41 [], .cut 18 [], .cut 18 [], .cut 37 [2052], .cut 42 [2052, 3174, 1025], .cut 2 [], .cut 2 [], .cut 51 [1060], .cut 26 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 29 [], .cut 16 [], .cut 28 [], .cut 29 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 18 [], .cut 29 [], .cut 29 []] (by decide +kernel)

def group48_1States : List Position := (readCodes 1 0xb63).map (stepNumber 0xffffffffffffffff nodeState48)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group48_1 : verifiedNodes 0xffffffffffffffff target 6 group48_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound48 : excluded 0xffffffffffffffff target 7 nodeState48 :=
  joinSelected (ps := (group48_0States ++ (group48_1States ++ []))) (codes := (readCodes 192 0x86461a61a82369c61c82361a61a86469c69a45661a41600571e00500561a00545671e45508782300700592700500582300508792708500061a14500092614500061a61a00092692600082382300086486400082382300086486400000500500086686600000500500086686645a92641a71561a71571592671545a61a716797823795715a2b715715823715797a2b71771500500545a20d00d45a00500571520d205ba7000ba7715000715715000715ba7000ba700092621a70d61a70d70d92670d00061a61a78f82378d70dc3370d70d82370d78fc3370f70d00500500041501500000500570d41540500000000070d00070d70d00070d00000015670dba7705000715705000ba7ba770d71570d0e40009050a30009050a30000a30e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group48_0 (verified_append group48_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
