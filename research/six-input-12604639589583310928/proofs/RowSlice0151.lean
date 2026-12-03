import RowSlice0150

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9
def group0_2States : List Position := (readCodes 21 0x551f41e41d41c41f31e31d31c31f21721e21d21521c21f50e50d50c50d40940).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 5 [], .cut 9 [], .cut 5 [], .cut 5 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState23 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000, 0x5555aaaa44448888], 6149008514510784648, 187647121197192, 6148820867389587456, 1)

def group23_0States : List Position := (readCodes 3 0xe50d50c50).map (stepNumber 0xffffaaaacccc8888 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 9 [], .cut 1 []] (by decide +kernel)

def nodeState24 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000, 0x5555aaaa00000000, 0x5555aaaa44448888], 6149008513365442560, 3435956360, 6149008514510784648, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0xffffaaaacccc8888 target 6 nodeState24 :=
  joinSelected (ps := []) (codes := (readCodes 55 0xa7a69c1d7d26d261d7c741d88641d8c74864864c748641d7d261d70d84974971d84978668664974d81d70d70d74978668644971d87977973d8797fb7fb77971d73d71d74dc79786c8647974974dc4976970e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro)

def group23_1States : List Position := (readCodes 24 0xe42d42542c42f32e32d32c32f51e51d51c51f41e41d41c41f31e31d31c31f21e21d21c21).map (stepNumber 0xffffaaaacccc8888 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group23_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1027], .cut 13 [1028], .cut 6 [1027], .cut 18 [], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 6 [1027], .cut 14 [], .cut 6 [1027], .cut 19 [], .cut 6 [1027], .cut 14 [], .cut 6 [1027], .cut 18 [], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 16 [], .cut 11 [], .cut 11 [], .cut 20 []] (by decide +kernel)

def nodeState25 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5050000040400000, 0x5555aaaa44448888], 5787125522249023488, 1085097073487644680, 6148820867389587456, 3)

def group25_0States : List Position := (readCodes 6 0xb54754942542a40940).map (stepNumber 0xffffaaaacccc8888 nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 5 [3074, 1061], .cut 5 [1028, 1059], .cut 11 [], .cut 16 [], .cut 0 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0xffffaaaacccc8888 target 6 nodeState25 :=
  joinSelected (ps := (group25_0States ++ [])) (codes := (readCodes 66 0x7a0c74a7a8748641d81d8864a7a864c741d81d8864d26864d371d71d7d37d26d268641d71d74d82dc0d88661d80d88662dc2dc4d81d81d80000000d74dc1d71d7797f2e3d77971d71d74dcf2e4dc0e41d71d7000d26d260001d71d70e4d260e4)) (by decide) (by decide) (by decide +kernel) (verified_append group25_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group23_2States : List Position := (readCodes 4 0xe52d52c52f42).map (stepNumber 0xffffaaaacccc8888 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_2 : verifiedNodes 0xffffaaaacccc8888 target 6 group23_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 16 [], .cut 11 [], .cut 20 []] (by decide +kernel)

def nodeState26 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5050a0a040408080, 0x5555000044440000, 0x5555aaaa44448888], 5787302131304267904, 1085097073487644680, 6149008514510784648, 3)

def group26_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xffffaaaacccc8888 nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3074, 1061], .cut 5 [2116, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0xffffaaaacccc8888 target 6 nodeState26 :=
  joinSelected (ps := (group26_0States ++ [])) (codes := (readCodes 27 0x69c1d81d70001d70008742dc8642dc8641d7d261d7864d37d378644974dc7977974dc0e41e81e80e4)) (by decide) (by decide) (by decide +kernel) (verified_append group26_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group23_3States : List Position := (readCodes 11 0xf54b54754f53e53d53c53f43e43d43c43).map (stepNumber 0xffffaaaacccc8888 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_3 : verifiedNodes 0xffffaaaacccc8888 target 6 group23_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 7 [1027], .cut 5 [], .cut 5 [1028], .cut 5 [1028]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xffffaaaacccc8888 target 7 nodeState23 :=
  joinSelected (ps := (group23_0States ++ ([nodeState24] ++ (group23_1States ++ ([nodeState25] ++ (group23_2States ++ ([nodeState26] ++ (group23_3States ++ [])))))))) (codes := (readCodes 164 0x69c000c74a7a8740008641d81d8000864a7a864000c741d81d8000864d26864000c331d71d7000c33d26d260008641d71d70004d82dc0d80004971d84970004972dc4970004d81d81d80004d80004d80004971d71d70004970000d70004d81d70d7000497864497000866d37866000866864864000497d374970004dc1d81d80007972dc7970007971d87970004dc2dc3d80004dc1d71d7000797f2e3d70007971d71d70004dcf2e4dc000797864797000c7aa6c86c000c7a864864000797a6c7970007974974970004dca6e4dc0004dc497497000797a6e6970004f41d81d80000e4a7a0e40000e41d81d80004f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState24] from ⟨nodeBound24, True.intro⟩) (verified_append group23_1 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group23_2 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group23_3 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))))))

def group0_3States : List Position := (readCodes 4 0xe32d32c32d51).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 6 [], .cut 13 [], .cut 6 []] (by decide +kernel)

def nodeState27 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf000a000c000800, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000], 1080874905886525440, 71776849219027080, 1085097073487644680, 3)

def group27_0States : List Position := (readCodes 24 0xb63a63963863b53a53953853b43743b62862a52952932532731631531431730630530430).map (stepNumber 0xffffaaaacccc8888 nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 2 [], .cut 1 [], .cut 2 [], .cut 0 [], .cut 0 [3139], .cut 0 [], .cut 0 [3139], .cut 5 [1091], .cut 13 [], .cut 7 [3106], .cut 7 [3106], .cut 6 [], .cut 21 [], .cut 6 [], .cut 5 [67], .cut 7 [], .cut 7 [3106], .cut 7 [3106], .cut 7 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 16 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0xffffaaaacccc8888 target 7 nodeState27 :=
  joinSelected (ps := (group27_0States ++ [])) (codes := (readCodes 114 0x864d36864c3369c69cc33d36c3386469c69c4d869c4984977a049749769c4974d87a04d7497864497866d37866866864864497d3749700069c69c0007a07a000069c69c0007a07a0000a6ca6c000864864000a6ca6c000864864000000a6e000d36d3679769c797797d3679700069c798797864797000a6ca6c000864864797a6c7970000004dc1d80001d82dc0002dc2dc0002dc1d80001d80e40000e42ec0002ec2ec0002ec0e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group27_0 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))

def group0_4States : List Position := (readCodes 7 0xe52d52c52f42e42d42c42).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 6 [], .cut 14 [], .cut 6 []] (by decide +kernel)

def nodeState28 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5500000044000000, 0x5555000044440000], 6124895494364725248, 71776849219027080, 6148820867389587456, 3)

def group28_0States : List Position := (readCodes 4 0x750650550450).map (stepNumber 0xffffaaaacccc8888 nodeState28)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group28_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group28_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 2 [], .cut 5 [], .cut 5 [3075]] (by decide +kernel)

end Rowsffffaaaacccc8888h9

end SixInput128114
