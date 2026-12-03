import RowSlice0286

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group322_1States : List Position := (readCodes 7 0xb65765754554a63663963).map (stepNumber 0xffffffffcccccccc nodeState322)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group322_1 : verifiedNodes 0xffffffffcccccccc target 6 group322_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [2149, 1120], .cut 27 [], .cut 16 [2116, 1088, 3139], .cut 64 [2149, 1120, 3140], .cut 26 [2149, 1120], .cut 1 [2, 2182, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound322 : excluded 0xffffffffcccccccc target 7 nodeState322 :=
  joinSelected (ps := (group322_0States ++ ([nodeState323] ++ (group322_1States ++ [])))) (codes := (readCodes 99 0x1c7864e3a82482369c69c823e3a82386469c69c82300082392728f28f92700092782328f28f4d869c49800000049800069c69c4d80004d84d828f28f00000000000028f0874d80000874d88234d88669278668668238234d89274d84dc0004dcba728f28fba700008f4dc28f08f1d828f28f78f00068f78f28f28f1d80001d80a328f28f0000007bb00028f28f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group322_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState323] from ⟨nodeBound323, True.intro⟩) (verified_append group322_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState324 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group324_0States : List Position := (readCodes 8 0x274074364264164064260160).map (stepNumber 0xffffffffcccccccc nodeState324)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group324_0 : verifiedNodes 0xffffffffcccccccc target 6 group324_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [98], .cut 136 [1093], .cut 51 [5], .cut 27 [], .cut 27 [], .cut 27 [2149, 1120], .cut 79 [5], .cut 27 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound324 : excluded 0xffffffffcccccccc target 7 nodeState324 :=
  joinSelected (ps := (group324_0States ++ [])) (codes := (readCodes 34 0x1c782469c82369c82392792782369c00069c00000000000000082392782392728f4dcba7ba74dc1d878f78f1d80a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group324_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group319_4States : List Position := (readCodes 9 0x864f54b54e54a54d54954c54854).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_4 : verifiedNodes 0xffffffffcccccccc target 7 group319_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [65], .cut 24 [2149, 1120], .cut 24 [2149, 1120], .cut 24 [2149, 1120], .cut 25 [2149, 1120], .cut 25 [2149, 1120], .cut 1 [2113], .cut 24 [2149, 1120], .cut 135 []] (by decide +kernel)

def nodeState325 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544044404, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5555555544444444], 361700865247298564, 1085102595741895692, 6148914690950186052, 0)

def group325_0States : List Position := (readCodes 7 0x375175353243043232132).map (stepNumber 0xffffffffcccccccc nodeState325)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group325_0 : verifiedNodes 0xffffffffcccccccc target 6 group325_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2051, 1124], .cut 8 [2051, 1126], .cut 1 [2, 2182, 1152], .cut 69 [], .cut 27 [], .cut 27 [2149, 1120, 2112], .cut 135 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound325 : excluded 0xffffffffcccccccc target 7 nodeState325 :=
  joinSelected (ps := (group325_0States ++ [])) (codes := (readCodes 29 0x8641c78231c70001c70003cf82386482386400028f00028f0004dc0000004dc1d878f78f1d80e40a30a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group325_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group319_5States : List Position := (readCodes 3 0xa64d64964).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_5 : verifiedNodes 0xffffffffcccccccc target 7 group319_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [2149, 1120], .cut 27 []] (by decide +kernel)

def nodeState326 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a88088808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcc0ccc0c, 0x3333333300000000, 0x5555555544444444], 723401730494597128, 1085102595741895692, 6148914690950186052, 2)

def group326_0States : List Position := (readCodes 4 0x375353343143).map (stepNumber 0xffffffffcccccccc nodeState326)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group326_0 : verifiedNodes 0xffffffffcccccccc target 6 group326_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2149, 1120], .cut 1 [2, 2182, 1152], .cut 79 [5], .cut 27 [2149, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound326 : excluded 0xffffffffcccccccc target 7 nodeState326 :=
  joinSelected (ps := (group326_0States ++ [])) (codes := (readCodes 27 0x8641c78231c70003cf86482386482300000028f00028fba74dc4dcba778f2dc2dc78f0a30e40e40a3)) (by decide) (by decide) (by decide +kernel) (verified_append group326_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group319_6States : List Position := (readCodes 6 0xf65e65d65c65f64b64).map (stepNumber 0xffffffffcccccccc nodeState319)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group319_6 : verifiedNodes 0xffffffffcccccccc target 7 group319_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 135 [], .cut 135 [98], .cut 64 [2149, 1120], .cut 66 [2149, 1120], .cut 64 [2149, 1120], .cut 64 [2149, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound319 : excluded 0xffffffffcccccccc target 8 nodeState319 :=
  joinSelected (ps := (group319_0States ++ ([nodeState320] ++ (group319_1States ++ (group319_2States ++ (group319_3States ++ ([nodeState322] ++ ([nodeState324] ++ (group319_4States ++ ([nodeState325] ++ (group319_5States ++ ([nodeState326] ++ (group319_6States ++ []))))))))))))) (codes := (readCodes 312 0x8649268240008231c71c70008239268230008641c71c70000003cf3cf0000001c71c70000003cf3cf0000001c71c700000082382300000092792700000082382300000092792700000069c69c00028f1c71c700028f69c28f0000001c71c700028f82328f00000092792700000082382300028f92728f0000000000870004dc1c71c7000ba73cf3cf000ba71c71c70004dc3cf3cf0004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc000ba7000ba70004dc0004dc0004dc000797000ba7000797000ba700008f0004dc28f08f0004dc0004dc000ba728f28f0001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f0001d80001d800078f00078f00078f00078f0001d80001d800078f28f28f0002dc0002dc0002dc28f28f00078f00068f00078fba778f0001d84dc1d80001d8ba71d800078f4dc78f0000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e8000b8f0000a3000b8f0000a30000a30001e80001e80001e828f28f0000a30000a30000a328f28f0001e80001e80002ab4dcb870000a3ba7b870000a34dc4dc0002abba72a30004b378f78f0000a3a7a0a30000a378f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group319_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState320] from ⟨nodeBound320, True.intro⟩) (verified_append group319_1 (verified_append group319_2 (verified_append group319_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState322] from ⟨nodeBound322, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState324] from ⟨nodeBound324, True.intro⟩) (verified_append group319_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState325] from ⟨nodeBound325, True.intro⟩) (verified_append group319_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState326] from ⟨nodeBound326, True.intro⟩) (verified_append group319_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

def group318_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_1 : verifiedNodes 0xffffffffcccccccc target 8 group318_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [], .cut 69 [], .cut 12 [], .cut 69 []] (by decide +kernel)

def nodeState327 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x5555555544444444], 3689348817305521152, 3422604288, 3689348813882916864, 1)

def group327_0States : List Position := (readCodes 25 0xc21f50e50d50c50f40740e40d40540c40f30e30d30c30f20720e20d20520c20f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_0 : verifiedNodes 0xffffffffcccccccc target 7 group327_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 7 [2149, 1088], .cut 0 [2149, 1088], .cut 2 [2149, 1088], .cut 8 [1061], .cut 9 [1059], .cut 9 [1059], .cut 1 [2149, 1088], .cut 8 [1061], .cut 8 [1061], .cut 12 [2149, 1088], .cut 143 [1059], .cut 133 [], .cut 134 [1059], .cut 1 [2149, 1088], .cut 1 [1061], .cut 16 [2116], .cut 8 [1061], .cut 1 [], .cut 1 [2149, 1088], .cut 136 [1061], .cut 36 [2149, 1088], .cut 112 [1061], .cut 137 [1059], .cut 3 [2149, 1088]] (by decide +kernel)

def group327_1States : List Position := (readCodes 7 0xf31e31d31c31f21e21d21).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_1 : verifiedNodes 0xffffffffcccccccc target 7 group327_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 138 [1061], .cut 3 [2149, 1088], .cut 3 [2149, 1088], .cut 6 [2149, 1088], .cut 13 [2149, 1088], .cut 6 [2149, 1088], .cut 6 [2149, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
