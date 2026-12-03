import RowSlice0285

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group0_0States : List Position := (readCodes 5 0xd20c20f10e10d10).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffffcccccccc target 9 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 0 [], .cut 2 [], .cut 8 [], .cut 9 []] (by decide +kernel)

def nodeState318 : Position := ([0xcc00cc00, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 3422604288, 3435973836, 71777214291247308, 2)

def group318_0States : List Position := (readCodes 16 0xc40840d30930530f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_0 : verifiedNodes 0xffffffffcccccccc target 8 group318_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [101], .cut 8 [], .cut 3 [133], .cut 4 [2149], .cut 0 [], .cut 131 [], .cut 0 [], .cut 0 [2149], .cut 3 [3205], .cut 132 [], .cut 9 [], .cut 1 [1125], .cut 9 [], .cut 12 [], .cut 12 [2149]] (by decide +kernel)

def nodeState319 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5555555544444444], 1085102595741895692, 3422604288, 1085102592520621068, 1)

def group319_0States : List Position := (readCodes 22 0xf40740e40640d40540c40440f30e30630d30c30430f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_0 : verifiedNodes 0xffffffffcccccccc target 7 group319_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 7 [2149, 1120], .cut 0 [2149, 1120], .cut 2 [2149, 1120], .cut 8 [1093], .cut 11 [1093], .cut 1 [2149, 1120], .cut 8 [1093], .cut 12 [2149, 1120], .cut 12 [2149, 1120], .cut 8 [1093], .cut 133 [], .cut 133 [], .cut 134 [1122], .cut 8 [], .cut 8 [1093], .cut 1 [1093], .cut 8 [1093], .cut 8 [], .cut 8 [1093], .cut 1 [3141], .cut 134 [1122]] (by decide +kernel)

def nodeState320 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcc0ccc0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group320_0States : List Position := (readCodes 21 0x863b53853b43743742642542442732532b51851741641541441631431b50750).map (stepNumber 0xffffffffcccccccc nodeState320)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group320_0 : verifiedNodes 0xffffffffcccccccc target 6 group320_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2149, 1120], .cut 1 [2149, 1120, 1127], .cut 6 [2149, 1120, 1127], .cut 6 [2149, 1120, 1127], .cut 4 [68, 1094], .cut 13 [1061], .cut 4 [2116, 1094], .cut 13 [1061], .cut 29 [2145, 1120], .cut 29 [2145, 1120], .cut 8 [1093, 1094], .cut 50 [1093, 1094], .cut 1 [67, 1094], .cut 8 [1093, 1094], .cut 1 [2115, 1094], .cut 50 [1093, 1094], .cut 8 [2117, 1094], .cut 69 [1061], .cut 29 [2145, 1120], .cut 29 [2145, 1120], .cut 26 [2149, 1120, 1127]] (by decide +kernel)

def nodeState321 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0fcc0ccc0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group321_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffcccccccc nodeState321)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group321_0 : verifiedNodes 0xffffffffcccccccc target 5 group321_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound321 : excluded 0xffffffffcccccccc target 6 nodeState321 :=
  joinSelected (ps := (group321_0States ++ [])) (codes := (readCodes 33 0x1c769c82369c86328f92728f82349849869c4d828f0000870878234d84d89274dc28f08f08f28f68f28f1d828f9079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group321_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group320_1States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xffffffffcccccccc nodeState320)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group320_1 : verifiedNodes 0xffffffffcccccccc target 6 group320_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 24 [1061, 1126], .cut 25 [3141, 1094], .cut 8 [1061], .cut 135 [1061], .cut 27 [1061], .cut 27 [1061], .cut 135 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound320 : excluded 0xffffffffcccccccc target 7 nodeState320 :=
  joinSelected (ps := (group320_0States ++ ([nodeState321] ++ (group320_1States ++ [])))) (codes := (readCodes 186 0x8641c71c7823bb08238231c71c7864bb08630003cf3cf0001c71c70003cf3cf0001c71c700082382300092792700082382300092792700069c69c28f1c71c728f69c28f0001c71c700082382328f92728f28f82328f0009279270000000874dc1c71c7ba73cf3cfba71c71c74dc3cf3cfba78238234dca2b4dc4dc8234dcba7a2ba23ba7000ba74dc0004dc4dc000797ba7000797ba700008f4dc28f08f4dc0004dcba728f28f1d81c71c778f69c78f78f1c71c71d869c1d700082382378fc3378f78f82378f000c33c231d80001d878f00078f78f00078f1d80001d878f28f28f2dc0002dc2dc28f28f78f00068f78fba778f1d84dc1d81d8ba71d878f4dc78f1e61c71c79079269079071c71c71e6926d180000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group320_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState321] from ⟨nodeBound321, True.intro⟩) (verified_append group320_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group319_1States : List Position := (readCodes 25 0xc51f41741e41641d41541c41441f31e31631d31c31431f21e21d21c21f60e60d60c60d50950).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_1 : verifiedNodes 0xffffffffcccccccc target 7 group319_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2116, 1088], .cut 16 [2116, 1088], .cut 136 [1093], .cut 36 [2149, 1120], .cut 112 [1093], .cut 137 [1091], .cut 3 [2149, 1120], .cut 138 [1093], .cut 3 [2149, 1120], .cut 3 [2149, 1120], .cut 6 [2149, 1120], .cut 6 [2149, 1120], .cut 13 [2149, 3168], .cut 6 [2149, 1120], .cut 6 [2149, 1120], .cut 6 [2149, 1120], .cut 4 [68], .cut 139 [], .cut 13 [], .cut 13 [2149, 3168], .cut 4 [2116], .cut 140 [98], .cut 13 [], .cut 139 [], .cut 48 [2149, 1120]] (by decide +kernel)

def group319_2States : List Position := (readCodes 25 0xf52e52d52c52f42742e42642d42542c42442f32732e32d32532c32f61e61d61c61f51e51d51).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_2 : verifiedNodes 0xffffffffcccccccc target 7 group319_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2149, 1120], .cut 19 [2149, 1120], .cut 48 [2149, 1120], .cut 33 [2149, 1120], .cut 141 [1093], .cut 15 [2149, 1120], .cut 34 [2149, 1120], .cut 8 [1093], .cut 8 [1093], .cut 8 [1093], .cut 8 [1093], .cut 50 [1093], .cut 50 [1093], .cut 1 [67], .cut 8 [1093], .cut 8 [1093], .cut 8 [1093], .cut 1 [2115], .cut 8 [1093], .cut 50 [1093], .cut 50 [1093], .cut 1 [2149, 1120], .cut 1 [2149, 1120], .cut 40 [2149, 1120], .cut 1 [2149, 1120]] (by decide +kernel)

def group319_3States : List Position := (readCodes 17 0xe63d63c63863f53e53a53d53953c53f43b43743f62e62d62c62).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_3 : verifiedNodes 0xffffffffcccccccc target 7 group319_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [1093], .cut 56 [1093], .cut 41 [1093], .cut 41 [1093], .cut 8 [2117], .cut 69 [], .cut 69 [], .cut 24 [2149, 1120], .cut 24 [2149, 1120], .cut 24 [2149, 1120], .cut 25 [2149, 1120], .cut 25 [2149, 1120], .cut 24 [2149, 1120], .cut 26 [2149, 1120], .cut 26 [2149, 1120], .cut 27 [2149, 1120], .cut 129 [1093]] (by decide +kernel)

def nodeState322 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group322_0States : List Position := (readCodes 13 0xa53653253953453752552651451a50650950450).map (stepNumber 0xffffffffcccccccc nodeState322)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group322_0 : verifiedNodes 0xffffffffcccccccc target 6 group322_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [98], .cut 59 [2149, 1120], .cut 136 [1093], .cut 142 [3074], .cut 6 [4, 2182, 1152], .cut 6 [2052, 2182, 1152], .cut 80 [1092, 3107], .cut 8 [1093, 3107], .cut 69 [], .cut 27 [], .cut 27 [], .cut 27 [2149, 1120], .cut 27 []] (by decide +kernel)

def nodeState323 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544044404, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5050505040404040], 361700865247298564, 1085102595741895692, 6148914690950186052, 0)

def group323_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState323)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group323_0 : verifiedNodes 0xffffffffcccccccc target 5 group323_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2051, 1124, 3140]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound323 : excluded 0xffffffffcccccccc target 6 nodeState323 :=
  joinSelected (ps := (group323_0States ++ [])) (codes := (readCodes 25 0x8231c79261c728f1c728f1c769c82482369c49849c49c0004dc1d878f78f1d869c0a369c0e3)) (by decide) (by decide) (by decide +kernel) (verified_append group323_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
