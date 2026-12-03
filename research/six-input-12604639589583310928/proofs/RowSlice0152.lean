import RowSlice0151

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9
def nodeState29 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5500aaaa44008888, 0x5555000044440000], 6125083141485922440, 187647121197192, 6124895494364725248, 1)

def group29_0States : List Position := (readCodes 10 0xa54954752552a51951a41941b21821).map (stepNumber 0xffffaaaacccc8888 nodeState29)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group29_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group29_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1027], .cut 21 [], .cut 14 [], .cut 0 [3075], .cut 14 [], .cut 6 [1027], .cut 11 [1027], .cut 19 [], .cut 5 [1028], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0xffffaaaacccc8888 target 6 nodeState29 :=
  joinSelected (ps := (group29_0States ++ [])) (codes := (readCodes 132 0x1d8f2e1d8000d3669c000f2e1d71d8d361d7864f2e864c33fb0e2cc33f2ef2e864fb0864c33a7ac338641d81d8864a7a864c331d81d84d8000498497f2e4974970004974d8f2e4d74972dc4978661d80d88662dc2dc4971d8497497864497866d37866866864864497d374974dcd3649c000f2e49c000d36f264dcf2e4dc4dc1d81d80002dc0dc0001d87974dc2dc7974dc8644dcc7aa6c86cc7a8648644dca6c4dc0004974974dca6e4dc4dc497497000a6ea664b31d81d80e4a7a0e40e41d81d84b3a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group29_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group28_1States : List Position := (readCodes 18 0xb65765664464754654554454763563753653553453952552951551).map (stepNumber 0xffffaaaacccc8888 nodeState28)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group28_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group28_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3075], .cut 19 [], .cut 5 [1027], .cut 14 [], .cut 16 [], .cut 13 [], .cut 16 [], .cut 13 [], .cut 11 [1027], .cut 19 [], .cut 7 [], .cut 7 [3074], .cut 7 [], .cut 7 [3074], .cut 7 [3074], .cut 7 [3074], .cut 6 [], .cut 5 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0xffffaaaacccc8888 target 7 nodeState28 :=
  joinSelected (ps := (group28_0States ++ ([nodeState29] ++ (group28_1States ++ [])))) (codes := (readCodes 81 0x69c864d36864c33000c33c33d36c33864000864864000864e3b000e3be3b000e3b8640008644d8000498497d364974970004974d8d364d7497000497fbb000fbbfbb000fbb497000497497864497866d37866866864864497d374970000007970000000000e40000e46bb0006bb6bb0006bb0e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group28_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group28_1 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))

def group0_5States : List Position := (readCodes 6 0xd53c53f43e43d43c43).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 16 [], .cut 11 []] (by decide +kernel)

def nodeState30 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xa0a0a0a08080808, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5555000044440000], 723401728347080712, 1085097073487644680, 6148820867389587456, 2)

def group30_0States : List Position := (readCodes 22 0xb64764963563b53a53953853b43743732632532432731631531431730630530430).map (stepNumber 0xffffaaaacccc8888 nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group30_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [69], .cut 9 [], .cut 5 [2117], .cut 9 [], .cut 5 [68], .cut 0 [2050], .cut 5 [2116], .cut 0 [2050], .cut 6 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 16 [], .cut 5 [2], .cut 7 [], .cut 7 [2049], .cut 7 [2049], .cut 7 [], .cut 11 [], .cut 5 [1026], .cut 11 [], .cut 11 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0xffffaaaacccc8888 target 7 nodeState30 :=
  joinSelected (ps := (group30_0States ++ [])) (codes := (readCodes 69 0x864d36864c337a07a0c33d36c338647a07a000000049800000069c000864864000c33c33000864864000c33c330000004d87970007974dc0004dc4dc0004dc7970007971d80001d82dc0002dc2dc0002dc1d80001d81e80001e80e40000e40e40000e41e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group30_0 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))

def nodeState31 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5050000040400000, 0x5555000044440000], 5787125522249023488, 1085097073487644680, 6148820867389587456, 3)

def group31_0States : List Position := (readCodes 8 0x750a50650250950550150450).map (stepNumber 0xffffaaaacccc8888 nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0xffffaaaacccc8888 target 6 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 8 [], .cut 8 [], .cut 19 [], .cut 5 [], .cut 5 [], .cut 5 [3074], .cut 5 [3074]] (by decide +kernel)

def nodeState32 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x3333222200000000, 0x5050aaaa40408888, 0x5555000044440000], 5787313169370220680, 187647121197192, 5787125522249023488, 1)

def group32_0States : List Position := (readCodes 4 0xa54954a52952).map (stepNumber 0xffffaaaacccc8888 nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 11 [], .cut 5 [1028], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0xffffaaaacccc8888 target 6 nodeState32 :=
  joinSelected (ps := (group32_0States ++ [])) (codes := (readCodes 132 0x1d81d71d700069c69c0001d71d71d869c1d8864d26864c331d71d7c33d26d268641d71d7c33a7ac338641d81d8864a7a864c331d81d84d869c4980001d71d700069c0d74d81d70d74d82dc0d88661d80d88662dc4974d81d84974d88644d8866d378668668648644d8d374d84dc1d71d779769c3d77971d71d74dc69c4dc4dc1d81d87972dc7977971d87974dc2dc3d8797864797c7aa6c86cc7a864864797a6c7977974d87974dca6e4dc4dc4d84d8797a6e7974b31d81d80e4a7a0e40e41d81d84b3a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group32_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group31_1States : List Position := (readCodes 14 0xb65765754654554454953553752652552452951551).map (stepNumber 0xffffaaaacccc8888 nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_1 : verifiedNodes 0xffffaaaacccc8888 target 6 group31_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074], .cut 19 [], .cut 6 [], .cut 13 [], .cut 6 [], .cut 13 [], .cut 5 [1026], .cut 11 [], .cut 7 [], .cut 7 [3073], .cut 7 [], .cut 7 [3073], .cut 16 [], .cut 5 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0xffffaaaacccc8888 target 7 nodeState31 :=
  joinSelected (ps := (group31_0States ++ ([nodeState32] ++ (group31_1States ++ [])))) (codes := (readCodes 57 0x7a0864e3a864c3369c69cc33e3ac3386469c69c864000864d37000d37d37000d378640008640000004974dc0004dc7970007977970007974dc0004dc0000000000e40000e40000000000000000000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group31_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append group31_1 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))

def group0_6States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffaaaacccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_6 : verifiedNodes 0xffffaaaacccc8888 target 7 group0_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffaaaacccc8888 target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState7] ++ ([nodeState9] ++ (group0_2States ++ ([nodeState23] ++ (group0_3States ++ ([nodeState27] ++ (group0_4States ++ ([nodeState28] ++ (group0_5States ++ ([nodeState30] ++ ([nodeState31] ++ (group0_6States ++ [])))))))))))))))) (codes := (readCodes 216 0x864d36864000c3369c69c000c33d36c3300086469c69c0004d869c4980004977a049700049769c4970004d87a04d7000497864497000866d37866000866864864000497d374970004dcd3649c00079769c797000797d367970004dc69c798000797864797000c7aa6c86c000c7a864864000797a6c7970007974974970004dca6e4dc0004dc497497000797a6e6970000000001d70001d88641d8000a7ac33c33000a7a8648640001d8c331d80001d88660d80002dc4974970002dc8662dc0001d84974970002dc0000dc0001d87977970001d80001d80002dc7977970000e469c69c0004b3d364b30004b369c69c0000e4d36fa0000000000d170001e84974970000e48660e40000e44974970001e88661e40002ec7977970000e4fb7f970000e47977970002ecfb72e40004b31d81d80000e4a7a0e40000e41d81d80004b3a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState30] from ⟨nodeBound30, True.intro⟩) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 7 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append group0_6 (show verifiedNodes 0xffffaaaacccc8888 target 7 [] from True.intro))))))))))))))))

end Rowsffffaaaacccc8888h9

end SixInput128114
