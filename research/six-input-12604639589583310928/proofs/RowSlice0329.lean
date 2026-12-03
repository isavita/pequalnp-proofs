import RowSlice0328

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound568 : excluded 0xffffffffcccccccc target 6 nodeState568 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c70a31c70e30a32ab2ab0a30a61c7bab1c70e6babbab0e60a30e60a39237971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group567_1States : List Position := (readCodes 14 0xb65765764664564464654454763663563463753553).map (stepNumber 0xffffffffcccccccc nodeState567)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group567_1 : verifiedNodes 0xffffffffcccccccc target 6 group567_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094], .cut 27 [2117, 1094], .cut 1 [2117, 35, 1127], .cut 36 [2117, 1094], .cut 1 [2117, 2083, 1127], .cut 36 [2117, 1094], .cut 17 [1061], .cut 46 [2117, 1094], .cut 175 [1061], .cut 66 [2117, 1094, 1095], .cut 12 [2049, 1094], .cut 64 [2117, 1094, 3143], .cut 12 [2053, 1094], .cut 27 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound567 : excluded 0xffffffffcccccccc target 7 nodeState567 :=
  joinSelected (ps := (group567_0States ++ ([nodeState568] ++ (group567_1States ++ [])))) (codes := (readCodes 174 0x69c0e40000e40a30000a30a30000a30e40000e40e41c71c70a30000a30a31c71c70e40000e40e60000e6bab000babbab000bab0e60000e60e60000e6bab1c71c7bab000bab0e61c71c7bab0a30a30e69270e60e60a30a3bab9279234dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7972dc0002dc78f00078f78f00078f2dc0002dc1d81c71c778f7a078f78f1c71c71d87a01d70000a30a378f4b378f78f0a378f0004b34a378f0e678f2dc4f62dc2dc0e62dc78f4f678f78fba77871d87977871d8ba71d878f79778f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group567_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState568] from ⟨nodeBound568, True.intro⟩) (verified_append group567_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState569 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55555555c4c4c4c4], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group569_0States : List Position := (readCodes 7 0x371271171071261061350).map (stepNumber 0xffffffffcccccccc nodeState569)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group569_0 : verifiedNodes 0xffffffffcccccccc target 6 group569_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1029], .cut 17 [1061], .cut 46 [2117, 1094], .cut 26 [2117, 1094], .cut 1 [2117, 1094, 1095], .cut 12 [1061], .cut 1 [2117, 1094, 3143]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound569 : excluded 0xffffffffcccccccc target 7 nodeState569 :=
  joinSelected (ps := (group569_0States ++ [])) (codes := (readCodes 67 0x69c8648238238641c78231c7864866babbab8668661c7bab1c78238668239234dc7977974dc1c73c71c71cf823797797a237974dc4dc7972dc78f78f2dc1c778f1c71d782378f78fc2378f2dc2dc78f7877871d878f0000000000001c70001c70000a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group569_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group566_1States : List Position := (readCodes 14 0x673573473772672572472771671571471661461951).map (stepNumber 0xffffffffcccccccc nodeState566)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group566_1 : verifiedNodes 0xffffffffcccccccc target 7 group566_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1056], .cut 17 [], .cut 46 [2117], .cut 26 [2117], .cut 1 [2117, 1062], .cut 12 [], .cut 1 [2117, 3110], .cut 15 [2117], .cut 46 [2117], .cut 15 [2117], .cut 174 [2117], .cut 41 [2117], .cut 46 [2117], .cut 41 [2117]] (by decide +kernel)

def nodeState570 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x55005500c400c400, 0x5555555544444444], 6124988955000620032, 71777214291247308, 6148914693106091204, 3)

def group570_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xffffffffcccccccc nodeState570)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group570_0 : verifiedNodes 0xffffffffcccccccc target 6 group570_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117], .cut 41 [2117, 1056], .cut 8 [], .cut 169 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound570 : excluded 0xffffffffcccccccc target 7 nodeState570 :=
  joinSelected (ps := (group570_0States ++ [])) (codes := (readCodes 37 0x3cf1c73cf1c78241c78231c7823a2ba2b8238261c7bab1c7866babbab8668238668239237971d878f78f1d80a32ab2ab0a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group570_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group566_2States : List Position := (readCodes 14 0xb76776775675575475765565774674574474764564).map (stepNumber 0xffffffffcccccccc nodeState566)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group566_2 : verifiedNodes 0xffffffffcccccccc target 7 group566_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 27 [2117], .cut 1 [2117, 35], .cut 36 [2117], .cut 1 [2117, 2083], .cut 36 [2117], .cut 66 [2117, 1056], .cut 64 [2117, 1056], .cut 1 [2117, 34], .cut 66 [2117, 1056], .cut 1 [2117, 2082], .cut 64 [2117, 1056], .cut 12 [2053], .cut 27 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound566 : excluded 0xffffffffcccccccc target 8 nodeState566 :=
  joinSelected (ps := (group566_0States ++ ([nodeState567] ++ ([nodeState569] ++ (group566_1States ++ ([nodeState570] ++ (group566_2States ++ []))))))) (codes := (readCodes 240 0x69c8640008648230008238230008238640008648640008648231c71c78230008238641c71c7866000866bab000babbab000bab866000866866000866bab1c71c7bab000bab8661c71c7bab823823866927866866823823bab9279234dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7972dc0002dc78f00078f78f00078f2dc0002dc1d81c71c778f7a078f78f1c71c71d87a01d778f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e40a30000a30a30000a30e40000e40e41c71c70a30000a30a31c71c70e40000e40000000000000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a30000000000001c71c7000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group566_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState567] from ⟨nodeBound567, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState569] from ⟨nodeBound569, True.intro⟩) (verified_append group566_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState570] from ⟨nodeBound570, True.intro⟩) (verified_append group566_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group401_6States : List Position := (readCodes 7 0xf41b41741f60b60e60a60).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_6 : verifiedNodes 0xffffffffcccccccc target 8 group401_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [2117], .cut 18 [], .cut 17 [], .cut 12 [], .cut 12 [], .cut 12 []] (by decide +kernel)

def nodeState571 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group571_0States : List Position := (readCodes 4 0xc21f40b40740).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_0 : verifiedNodes 0xffffffffcccccccc target 7 group571_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 16 [36], .cut 12 [1061], .cut 3 [2117, 1094]] (by decide +kernel)

def nodeState572 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group572_0States : List Position := (readCodes 5 0x630530830430030).map (stepNumber 0xffffffffcccccccc nodeState572)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group572_0 : verifiedNodes 0xffffffffcccccccc target 6 group572_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1094], .cut 13 [69, 1094], .cut 43 [2117, 1094], .cut 147 [2117, 1094], .cut 13 [69, 1094]] (by decide +kernel)

def nodeState573 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group573_0States : List Position := (readCodes 14 0xb42842a32932b51851a31931b40840a30930a20920).map (stepNumber 0xffffffffcccccccc nodeState573)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group573_0 : verifiedNodes 0xffffffffcccccccc target 5 group573_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 75 [2117, 3232, 1127], .cut 70 [3170, 1094], .cut 13 [69, 1157, 3073, 1160], .cut 6 [2117, 1157, 3073, 1160], .cut 70 [3170, 1094], .cut 147 [2117, 1094], .cut 147 [2117, 1094], .cut 8 [2117, 1157, 3073, 1160], .cut 41 [2117, 1157, 3073, 1160], .cut 42 [2117, 1094], .cut 7 [2117, 1094], .cut 53 [3205, 1094], .cut 176 [36, 1094], .cut 147 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound573 : excluded 0xffffffffcccccccc target 6 nodeState573 :=
  joinSelected (ps := (group573_0States ++ [])) (codes := (readCodes 180 0xe41c71c70a3bb00a30a31c71c70e4bb0fa00e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279231e6926d189071c71c79079269071e61c71c70000a30a39076bb9079070a39070006bbb8f9070e6087000fbb0870000e60e6907fbb9070001c71c77973cf3c77971c71c70003cf1cfba70a3f977972ab7977970a3797ba72ab2a37970e6797000babba30000e6697797bab697797907907ba7b0f90fba7907907797b0fb071d81c71c778f69c78f78f1c71c71d869c1d70000a3f8f78f4b378f78f0a378f0004b34a378f0e678f0004f60f60000e668f78f4f668f78f907907000d1791700090790778fd17d0778fba77871d87977871d8ba71d878f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group573_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
