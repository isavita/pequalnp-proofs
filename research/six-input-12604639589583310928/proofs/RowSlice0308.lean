import RowSlice0307

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound438 : excluded 0xffffffffcccccccc target 7 nodeState438 :=
  joinSelected (ps := (group438_0States ++ (group438_1States ++ []))) (codes := (readCodes 243 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab9270874dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7970001c71c700069c69c0001c71c700069c69c000823823000c33c33000823823000c33c33000866866000c76c76000866866000c76c760007977970004dc4dc0007977970004dc4dc1d81c71c778f69c78f78f1c71c71d869c1d700082382378fc3378f78f82378f000c33c3378f86678f000c76c7600086686678fc7678f78fba77871d87977871d8ba71d878f79778f0000002dc0e41c71c79079269079071c71c70e49260e30a3000b8f9078239079070009070a38230a39070009070a38660a30a3000807907866807b0f797b07907ba7907907797907b0fba790f4b3000d179070009079070009074b30004b34b378f78f90700090790778f9074b3000917)) (by decide) (by decide) (by decide +kernel) (verified_append group438_0 (verified_append group438_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def nodeState439 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group439_0States : List Position := (readCodes 2 0x161360).map (stepNumber 0xffffffffcccccccc nodeState439)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group439_0 : verifiedNodes 0xffffffffcccccccc target 6 group439_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1184], .cut 1 [2117, 1184, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound439 : excluded 0xffffffffcccccccc target 7 nodeState439 :=
  joinSelected (ps := (group439_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c78238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c769c1c769c823c33823c33866c76866c767974dc7974dc1c778f1c71d782378f78fc3378fc7686678f7877871d878f2dc1c70a31c70e30a38230000a70a38667970a37972a34b30a30a34b378f0a378f4b31c769c1c769c000)) (by decide) (by decide) (by decide +kernel) (verified_append group439_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group437_1States : List Position := (readCodes 1 0x960).map (stepNumber 0xffffffffcccccccc nodeState437)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group437_1 : verifiedNodes 0xffffffffcccccccc target 7 group437_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1152]] (by decide +kernel)

def nodeState440 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1077952576, 3233857728, 6148914690950186052, 0)

def group440_0States : List Position := (readCodes 1 0x330).map (stepNumber 0xffffffffcccccccc nodeState440)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group440_0 : verifiedNodes 0xffffffffcccccccc target 6 group440_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 130 [3205]] (by decide +kernel)

def nodeState441 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5555555544444444], 3689348814960869440, 1077952576, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound441 : excluded 0xffffffffcccccccc target 6 nodeState441 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x1c71c782369c69c82669c86682386608708749c7977974dc4dc7977974dc7974dc4dc79792669c92669c823c33823c33866c764d84d87974dc7974dc1d878f78f1d81d878f78f1d878f0d886678f7877871d878f2dc69c9079070e3b8f9079070a39070a3807807b0790790790fd179079074b378f907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound440 : excluded 0xffffffffcccccccc target 7 nodeState440 :=
  joinSelected (ps := (group440_0States ++ ([nodeState441] ++ []))) (codes := (readCodes 91 0x82469c82369c69c82669c86682386682392349c7977974dc79782b8237977974dc4dc79792669c92669c823c33823c33866c764d84d87974dc7974dc1d878f78f1d878fc3382378f78f0d886678f7877871d878f2dc69c0a369c0e31e60a70a30a31e47970a37972a34b30a30a34b378f0a378f4b31c70000877974dc7974dc00078f1d878f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group440_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState441] from ⟨nodeBound441, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group437_2States : List Position := (readCodes 13 0xb51751551851731631531431621421b70a70970).map (stepNumber 0xffffffffcccccccc nodeState437)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group437_2 : verifiedNodes 0xffffffffcccccccc target 7 group437_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [], .cut 27 [2117, 1184], .cut 17 [1154], .cut 0 [2117], .cut 0 [2117], .cut 6 [2117], .cut 1 [2117, 1190], .cut 6 [69, 2150], .cut 1 [2117, 3238], .cut 12 [1157], .cut 65 [1154], .cut 12 [1157], .cut 12 [1157]] (by decide +kernel)

def nodeState442 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group442_0States : List Position := (readCodes 24 0xb62a62962862b52a52952852b42a42942842b32a32932832b51851a41941b21721b50750).map (stepNumber 0xffffffffcccccccc nodeState442)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group442_0 : verifiedNodes 0xffffffffcccccccc target 6 group442_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1157], .cut 12 [1157, 1094], .cut 12 [2181, 1094], .cut 13 [69, 1094], .cut 13 [69, 1094], .cut 6 [2117, 1184, 1127], .cut 70 [1061], .cut 166 [2117, 1094], .cut 146 [2117, 1094], .cut 147 [2117, 1094], .cut 69 [2117, 1094], .cut 146 [2117, 1094], .cut 1 [2117, 101, 1127], .cut 7 [2117, 1094], .cut 6 [2117, 1184, 1127], .cut 1 [2117, 3173, 1127], .cut 115 [2117, 1094], .cut 48 [2117, 1094, 1223], .cut 19 [2117, 3238, 1127], .cut 12 [3108, 1094], .cut 34 [2117, 1094], .cut 46 [2117, 1094], .cut 168 [2117, 1094], .cut 34 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound442 : excluded 0xffffffffcccccccc target 7 nodeState442 :=
  joinSelected (ps := (group442_0States ++ [])) (codes := (readCodes 174 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7970001c71c700069c69c0001c71c700069c69c0000a30a30004b34b30000a30a30004b34b30000e60e60004f64f60000e60e60004f64f60007977970004dc4dc0007977970004dc4dc1d81c71c778f69c78f78f1c71c71d869c1d70000a30a378f4b378f78f0a378f0004b34b378f0e678f0004f64f60000e60e678f4f678f78fba77871d87977871d8ba71d878f79778f0000002dc000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group442_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState443 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group443_0States : List Position := (readCodes 1 0x360).map (stepNumber 0xffffffffcccccccc nodeState443)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group443_0 : verifiedNodes 0xffffffffcccccccc target 6 group443_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound443 : excluded 0xffffffffcccccccc target 7 nodeState443 :=
  joinSelected (ps := (group443_0States ++ [])) (codes := (readCodes 63 0x1c78231c786369c1c769c1c78238668239231c73c71c71cf823797797a237974dc4dc7971c769c1c769c823c33823c33866c76866c767974dc7974dc1c778f1c71d782378f78fc3378fc7686678f7877871d878f2dc1c79261c7e1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group443_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group437_3States : List Position := (readCodes 23 0xb73a73973873b63a63963863b53a53953853b43a43943843a62962a52952b32732961).map (stepNumber 0xffffffffcccccccc nodeState437)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group437_3 : verifiedNodes 0xffffffffcccccccc target 7 group437_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1152], .cut 12 [2181], .cut 13 [69], .cut 13 [69], .cut 6 [2117, 1184], .cut 48 [2117, 1184], .cut 19 [2117, 1184], .cut 146 [2117], .cut 147 [2117], .cut 69 [2117], .cut 146 [2117], .cut 1 [2117, 101], .cut 7 [2117], .cut 6 [2117, 1184], .cut 1 [2117, 3173], .cut 1 [2117, 69], .cut 48 [2117, 1184], .cut 19 [2117, 1184], .cut 1 [2117, 3141], .cut 34 [2117], .cut 46 [2117], .cut 168 [2117], .cut 34 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound437 : excluded 0xffffffffcccccccc target 8 nodeState437 :=
  joinSelected (ps := (group437_0States ++ ([nodeState438] ++ ([nodeState439] ++ (group437_1States ++ ([nodeState440] ++ (group437_2States ++ ([nodeState442] ++ ([nodeState443] ++ (group437_3States ++ [])))))))))) (codes := (readCodes 270 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7970001c71c700069c69c0001c71c700069c69c000823823000c33c33000823823000c33c33000866866000c76c76000866866000c76c760007977970004dc4dc0007977970004dc4dc1d81c71c778f69c78f78f1c71c71d869c1d778f82378f000c33c3300082382378fc3378f78f86678f000c76c7600086686678fc7678f78fba77871d87977871d8ba71d878f79778f0000002dc0e41c71c70a39260a30a31c71c70e49260e30000000000000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b30004b30a30000a30a30000a34b30004b34b378f78f0a30000a30a378f78f4b30004b30001c71c700069c69c0001c71c700069c69c0000000000000000870007977970004dc4dc0007977970004dc4dc00000000000078f78f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group437_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState438] from ⟨nodeBound438, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState439] from ⟨nodeBound439, True.intro⟩) (verified_append group437_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState440] from ⟨nodeBound440, True.intro⟩) (verified_append group437_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState442] from ⟨nodeBound442, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState443] from ⟨nodeBound443, True.intro⟩) (verified_append group437_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
