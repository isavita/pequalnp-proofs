import RowSlice0290

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group318_2States : List Position := (readCodes 18 0xf41e41d41c41f31b31731f60b60e60a60d60960c60860d50950550).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_2 : verifiedNodes 0xffffffffcccccccc target 8 group318_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 16 [2116], .cut 16 [2116], .cut 69 [], .cut 69 [], .cut 124 [], .cut 124 [], .cut 35 [], .cut 112 [], .cut 154 [], .cut 153 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 12 [2149], .cut 143 [], .cut 133 [], .cut 134 []] (by decide +kernel)

def nodeState347 : Position := ([0xcc00cc00, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group347_0States : List Position := (readCodes 25 0xf52b52e52d52c52852f42e42d42c42f32e32d32c32f61e61d61c61f51b51751f50b50750350).map (stepNumber 0xffffffffcccccccc nodeState347)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group347_0 : verifiedNodes 0xffffffffcccccccc target 7 group347_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [68], .cut 8 [], .cut 16 [68], .cut 8 [1061], .cut 1 [2149], .cut 1 [2149, 1094], .cut 1 [2149, 1094], .cut 136 [1061], .cut 36 [2149, 1094], .cut 112 [1061], .cut 137 [1061], .cut 3 [2149, 1094], .cut 138 [1061], .cut 3 [2149, 1094], .cut 3 [2149, 1094], .cut 6 [2149, 1094], .cut 13 [2149, 1094], .cut 6 [2149, 1094], .cut 6 [2149, 1094], .cut 29 [2145], .cut 29 [2145], .cut 7 [2149, 1094], .cut 2 [2149, 1094], .cut 29 [2145], .cut 29 [2145]] (by decide +kernel)

def group347_1States : List Position := (readCodes 23 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62d62c62).map (stepNumber 0xffffffffcccccccc nodeState347)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group347_1 : verifiedNodes 0xffffffffcccccccc target 7 group347_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [2149, 1094], .cut 141 [1061], .cut 15 [2149, 1094], .cut 34 [2149, 1094], .cut 8 [1061], .cut 8 [1061], .cut 8 [1061], .cut 50 [1061], .cut 8 [1061], .cut 8 [1061], .cut 8 [1061], .cut 1 [2149, 1094], .cut 41 [1061], .cut 56 [1061], .cut 41 [1061], .cut 41 [1061], .cut 29 [2145], .cut 143 [1061], .cut 134 [1061], .cut 29 [2145], .cut 26 [2149, 1094], .cut 27 [2149, 1094], .cut 129 [1061]] (by decide +kernel)

def nodeState348 : Position := ([0xcc00cc00, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group348_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xffffffffcccccccc nodeState348)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group348_0 : verifiedNodes 0xffffffffcccccccc target 6 group348_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1061], .cut 153 [1061], .cut 69 [1061], .cut 135 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound348 : excluded 0xffffffffcccccccc target 7 nodeState348 :=
  joinSelected (ps := (group348_0States ++ [])) (codes := (readCodes 26 0x1c769c82369c863823927927823087c7aba7ba7c7a1d878f78f1d81e69079071e6000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group348_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group347_2States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState347)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group347_2 : verifiedNodes 0xffffffffcccccccc target 7 group347_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2145], .cut 36 [2149, 1094], .cut 29 [2145], .cut 137 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound347 : excluded 0xffffffffcccccccc target 8 nodeState347 :=
  joinSelected (ps := (group347_0States ++ (group347_1States ++ ([nodeState348] ++ (group347_2States ++ []))))) (codes := (readCodes 184 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c7000bab823823000087927087000087823087000bab927923000c7a1c71c7000ba73cf3cf000ba71c71c7000c7a3cf3cf000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7087087000c7a28f28f000c7a087087000ba728f28f0001d81c71c700078f69c78f00078f1c71c70001d869c1d700000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078fba778f0001d8fb71d80001d8ba71d800078ffb778f0001e61c71c70009079269070009071c71c70001e6926d180000000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group347_0 (verified_append group347_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState348] from ⟨nodeBound348, True.intro⟩) (verified_append group347_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group318_3States : List Position := (readCodes 25 0xe43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61e61d61c61d51951).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_3 : verifiedNodes 0xffffffffcccccccc target 8 group318_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2116], .cut 16 [2116], .cut 136 [], .cut 36 [2149], .cut 112 [], .cut 137 [], .cut 3 [2149], .cut 138 [], .cut 3 [2149], .cut 3 [2149], .cut 6 [2149], .cut 13 [2149], .cut 6 [2149], .cut 6 [2149], .cut 48 [2149], .cut 48 [2149], .cut 19 [2149], .cut 48 [2149], .cut 33 [2149], .cut 141 [], .cut 15 [2149], .cut 34 [2149], .cut 8 [], .cut 8 [], .cut 8 []] (by decide +kernel)

def group318_4States : List Position := (readCodes 16 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43).map (stepNumber 0xffffffffcccccccc nodeState318)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group318_4 : verifiedNodes 0xffffffffcccccccc target 8 group318_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [], .cut 1 [2149], .cut 1 [2149], .cut 40 [2149], .cut 1 [2149], .cut 41 [], .cut 56 [], .cut 41 [], .cut 41 [], .cut 24 [2149], .cut 24 [2149], .cut 25 [2149], .cut 24 [2149], .cut 26 [2149], .cut 27 [2149], .cut 129 []] (by decide +kernel)

def nodeState349 : Position := ([0xcc00cc00, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group349_0States : List Position := (readCodes 5 0x560160860460060).map (stepNumber 0xffffffffcccccccc nodeState349)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group349_0 : verifiedNodes 0xffffffffcccccccc target 7 group349_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [], .cut 69 [3074], .cut 153 [], .cut 153 []] (by decide +kernel)

def nodeState350 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x50505050cc40cc40, 0x5555555544444444], 5787213829125491776, 3422604288, 5787213826776645696, 1)

def group350_0States : List Position := (readCodes 3 0x365263163).map (stepNumber 0xffffffffcccccccc nodeState350)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group350_0 : verifiedNodes 0xffffffffcccccccc target 6 group350_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 8 [3141, 3107], .cut 38 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound350 : excluded 0xffffffffcccccccc target 7 nodeState350 :=
  joinSelected (ps := (group350_0States ++ [])) (codes := (readCodes 99 0x69ce3a69ce3a3cf00082469c82369c82392792782382392792782349869c4d84d80000004d828f4d88668234d8c3a79779769cc7a7977974dcc7a797797c7a79782b82379779786e4d87971d878f78f1d81d878f78f1d81d878f78f1d878f83382378f78f0d82dc78f7877871d878f69cb8fb8f0e30a3b8fb8f0a30a3b8fb8f0a3907b8f0a34d8b8fb87b87797b8f78fb8f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group350_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group349_1States : List Position := (readCodes 25 0x465964564763663563463762662562462761a61661261961561161461b60760360a60660260).map (stepNumber 0xffffffffcccccccc nodeState349)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group349_1 : verifiedNodes 0xffffffffcccccccc target 7 group349_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [], .cut 69 [3074], .cut 135 [], .cut 135 [2149], .cut 135 [2], .cut 62 [2149], .cut 137 [], .cut 137 [], .cut 59 [2149], .cut 136 [], .cut 136 [], .cut 142 [3074], .cut 72 [2149], .cut 6 [2149, 37], .cut 34 [2149], .cut 6 [2149, 2085], .cut 34 [2149], .cut 8 [], .cut 80 [3074], .cut 8 [], .cut 8 [3074], .cut 1 [2149, 1059], .cut 27 [2149], .cut 64 [2149]] (by decide +kernel)

def group349_2States : List Position := (readCodes 5 0xb76776765665565).map (stepNumber 0xffffffffcccccccc nodeState349)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group349_2 : verifiedNodes 0xffffffffcccccccc target 7 group349_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2116, 3106], .cut 64 [2149], .cut 64 [2149, 3107], .cut 26 [2149], .cut 1 [2149, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound349 : excluded 0xffffffffcccccccc target 8 nodeState349 :=
  joinSelected (ps := (group349_0States ++ ([nodeState350] ++ (group349_1States ++ (group349_2States ++ []))))) (codes := (readCodes 78 0x1c7864e3a82482369c69c823e3a82386469c69c823000823927000927927000927823000823000000087c7a000c7aba7000ba7ba7000ba7c7a000c7a1d80001d878f00078f78f00078f1d80001d80a30000a30000000000000000000a30000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group349_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState350] from ⟨nodeBound350, True.intro⟩) (verified_append group349_1 (verified_append group349_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

end Rowsffffffffcccccccch11

end SixInput128114
