import RowSlice0148

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9
def nodeState8 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a00000000, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000, 0x5555aaaa44448888], 6149008514510784648, 187647121197192, 6148820867389587456, 1)

def group8_0States : List Position := (readCodes 2 0x352152).map (stepNumber 0xffffaaaacccc8888 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 5 [3074, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffaaaacccc8888 target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 58 0x69c8741d88641d88641d7d261d70d84974971d84d81d70d70d7497d37864497a7a1d8a7a1d80001d70001d7864d37864d378661d87977973d81d73d71d74dc79786c8647974974dc497697797c7ac7a7971d81e81d8a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group7_1States : List Position := (readCodes 18 0xa54954b63a63963863b53a53953853b43743642442732632532432).map (stepNumber 0xffffaaaacccc8888 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group7_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 6 [3140], .cut 6 [3140], .cut 1 [], .cut 5 [69], .cut 5 [34], .cut 7 [3108], .cut 7 [3108], .cut 5 [3106], .cut 5 [2], .cut 9 [], .cut 9 [], .cut 5 [3074], .cut 7 [3108], .cut 7 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffaaaacccc8888 target 7 nodeState7 :=
  joinSelected (ps := (group7_0States ++ ([nodeState8] ++ (group7_1States ++ [])))) (codes := (readCodes 180 0x864d36864c3369c69cc33d36c3386469c69c4d869c4984977a049749769c4974d87a04d7497864497000d37d37000864864497d37497000e3ae3a00069c69c000e3ae3a00069c69c000864864000d37d37000864864000d37d370000008664dcd3649c79769c797797d367974dc69c798797864797c7aa6c86cc7a864864797a6c7977974974974dc0004dc4dc497497797000697797000797c7a000c7ac7a000c7a7970007970000001d71d88641d8a7ac33c33a7a8648641d8c331d81d80000d82dc4974972dc0002dc1d84974971d80001d8a7a000a7aa7a000a7a1d80001d82dc0000dc1d87977971d80001d82dc7977971e869c69c000d36d3600069c69c1e8d36fa0000000d170000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group7_1 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))

def nodeState9 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000], 3689330052606757000, 3435956360, 3689330049170800640, 1)

def group9_0States : List Position := (readCodes 21 0xe41d41c41841f31e31d31c31f21721e21d21521c21f50e50d50c50f40b40740).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [1061], .cut 5 [1061], .cut 5 [1061], .cut 1 [], .cut 5 [1061], .cut 5 [1061], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060]] (by decide +kernel)

def nodeState10 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33330000cccc0000, 0x33332222cccc8888, 0x5555000044440000], 3689292523182489600, 187647121197192, 3689330052606757000, 3)

def nodeState11 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0x30302020c0c0808, 0xf0f0a0a0c0c0808, 0x33330000cccc0000, 0x5555000044440000], 217019414859221000, 1085097073487644680, 3689330052606757000, 0)

def group11_0States : List Position := (readCodes 1 0x120).map (stepNumber 0xffffaaaacccc8888 nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffaaaacccc8888 target 4 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffaaaacccc8888 target 5 nodeState11 :=
  joinSelected (ps := (group11_0States ++ [])) (codes := (readCodes 25 0x1d71d769c1d869c7a069c7a069c7a069c7a02dc1d82dc1d84977974dc4dc797d170e4000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro))

def group10_0States : List Position := (readCodes 7 0xa54954a53953b43743642).map (stepNumber 0xffffaaaacccc8888 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 0 [1060], .cut 0 [1060], .cut 9 [1060], .cut 10 [3076], .cut 9 [1060], .cut 10 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffaaaacccc8888 target 6 nodeState10 :=
  joinSelected (ps := ([nodeState11] ++ (group10_0States ++ []))) (codes := (readCodes 123 0x86469c69c000fb0fb000069c69c864fb08641d869c1d7000fb01d700069c69c1d8fb01d8000000c644d869c4984977a049749769c4974d87a04d7fbb864864497000497497864497fbb000fbb8662dc2dc4971d84974972dc4978661d80d84dcd3649c79769c797797d367974dc69c798fb7864864797a6c797797864797fb7a6ca64fb71d81d87972dc7977971d8797fb72dc0dc7974974974dca6e4dc4dc497497797a6e6971e61d81d8d17a7ad17d171d8d171e6a7a1e6)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro)))

def group9_1States : List Position := (readCodes 2 0x551f41).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1060], .cut 0 [1060]] (by decide +kernel)

def nodeState12 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000, 0x5555aaaa44448888], 6149008514510784648, 187647121197192, 6148820867389587456, 1)

def group12_0States : List Position := (readCodes 1 0x850).map (stepNumber 0xffffaaaacccc8888 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 []] (by decide +kernel)

def nodeState13 : Position := ([0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000, 0x5555aaaa00000000, 0x5555aaaa44448888], 6149008513365442560, 3435956360, 6149008514510784648, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffffaaaacccc8888 target 5 nodeState13 :=
  joinSelected (ps := []) (codes := (readCodes 54 0xa5c69c1d71e6d171d71d88641d84f4d17864d170e41d7c241d78640d84974971d8497c170e64974d81d70d70d7864497497d331d87977973d87973e6d177971d73d71d74dc864797797a644974dc497697)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro)

def group12_1States : List Position := (readCodes 1 0x542).map (stepNumber 0xffffaaaacccc8888 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_1 : verifiedNodes 0xffffaaaacccc8888 target 5 group12_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [1060]] (by decide +kernel)

def nodeState14 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5050000040400000, 0x5555aaaa44448888], 5787125522249023488, 1085097073487644680, 6148820867389587456, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffffaaaacccc8888 target 5 nodeState14 :=
  joinSelected (ps := []) (codes := (readCodes 22 0x7a01d88641d8c641d7d281d78640d80d82dc1d80d71d73d71d74dc1d7d171d71e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro)

def group12_2States : List Position := (readCodes 4 0xb54754653453).map (stepNumber 0xffffaaaacccc8888 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_2 : verifiedNodes 0xffffaaaacccc8888 target 5 group12_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [36], .cut 10 [3076], .cut 5 [1061], .cut 5 [1061, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffaaaacccc8888 target 6 nodeState12 :=
  joinSelected (ps := (group12_0States ++ ([nodeState13] ++ (group12_1States ++ ([nodeState14] ++ (group12_2States ++ [])))))) (codes := (readCodes 123 0x69cc741d81d88640008648641d81d8c74000c648641d71d7c33fb0c24c331d71d7864fb08644d82dc0d84971d84974972dc4974d81d81d84d80004d84971d71d74970000d74d81d70d7fbb864864497d37497497864497fbbd37d334dc1d81d87972dc7977971d87974dc2dc3d84dc1d71d7797f2e3d77971d71d74dcf2e4dcfb7864864797a6c797797864797fb7a6ca647974974974dca6e4dc4dc497497797a6e6970001d81d8d17a7ad17d171d8d17000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group12_1 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group12_2 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))))))

end Rowsffffaaaacccc8888h9

end SixInput128114
