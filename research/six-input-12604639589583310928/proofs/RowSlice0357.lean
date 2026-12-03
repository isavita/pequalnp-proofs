import RowSlice0356

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group711_1States : List Position := (readCodes 24 0xc32f61b61761d60960560f50b50750350f40b40e40a40d40940c40840f30b30e30a30d30).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_1 : verifiedNodes 0xffffffffcccccccc target 7 group711_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [1061], .cut 35 [1061], .cut 35 [1061], .cut 8 [1061], .cut 187 [2053, 1094], .cut 12 [1061], .cut 12 [2053, 1094], .cut 27 [1061], .cut 35 [1061], .cut 27 [1061], .cut 27 [5, 1094], .cut 12 [1061], .cut 35 [1061], .cut 16 [4], .cut 35 [1061], .cut 16 [4], .cut 35 [1061], .cut 36 [1061], .cut 1 [1061, 1062], .cut 36 [1061], .cut 36 [1061], .cut 36 [1061], .cut 36 [1061], .cut 3 [2053, 1094]] (by decide +kernel)

def nodeState713 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group713_0States : List Position := (readCodes 6 0x341041340240140040).map (stepNumber 0xffffffffcccccccc nodeState713)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group713_0 : verifiedNodes 0xffffffffcccccccc target 6 group713_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2053, 1094], .cut 0 [1124, 1094], .cut 0 [1061], .cut 188 [1061], .cut 0 [2053, 1094], .cut 7 [2053, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound713 : excluded 0xffffffffcccccccc target 7 nodeState713 :=
  joinSelected (ps := (group713_0States ++ [])) (codes := (readCodes 60 0x8248238238634d80870874d8823087087923926e3a926e3a823e3b823e3b087fbb087fbb926ba7926b2682382b823a2308708f0872877971d89369261d88231d81d8c2308709708748778fba71d8000907907000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group713_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group711_2States : List Position := (readCodes 17 0xc43f62e62d62c62f52b52e52d52c52852f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_2 : verifiedNodes 0xffffffffcccccccc target 7 group711_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2053, 1094], .cut 3 [2053, 1094], .cut 6 [2053, 1094], .cut 13 [2053, 1094], .cut 6 [2053, 1094], .cut 6 [2053, 1094], .cut 29 [2049], .cut 29 [2049], .cut 7 [2053, 1094], .cut 2 [2053, 1094], .cut 29 [2049], .cut 29 [2049], .cut 33 [2053, 1094], .cut 168 [1061], .cut 15 [2053, 1094], .cut 34 [2053, 1094], .cut 50 [2053, 1094]] (by decide +kernel)

def nodeState714 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group714_0States : List Position := (readCodes 4 0x350250150050).map (stepNumber 0xffffffffcccccccc nodeState714)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group714_0 : verifiedNodes 0xffffffffcccccccc target 6 group714_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [5, 1094], .cut 27 [1091, 1094], .cut 27 [1061], .cut 38 [1061]] (by decide +kernel)

def nodeState715 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

def group715_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState715)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group715_0 : verifiedNodes 0xffffffffcccccccc target 5 group715_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1091, 1094, 1], .cut 38 [1061, 4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound715 : excluded 0xffffffffcccccccc target 6 nodeState715 :=
  joinSelected (ps := (group715_0States ++ [])) (codes := (readCodes 24 0x82482382386308728f0879237977974dca2378f1d81d878fb0f907907b0f000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group715_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group714_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState714)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group714_1 : verifiedNodes 0xffffffffcccccccc target 6 group714_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2053, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound714 : excluded 0xffffffffcccccccc target 7 nodeState714 :=
  joinSelected (ps := (group714_0States ++ ([nodeState715] ++ (group714_1States ++ [])))) (codes := (readCodes 44 0x824823823863926b2e926b2e8230008230004d80870874d882308708792328f4dcb2e9264dc8234dc4dca237970874dc78f1d81d878fb0f907907b0f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group714_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState715] from ⟨nodeBound715, True.intro⟩) (verified_append group714_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group711_3States : List Position := (readCodes 7 0xc63f53e53d53c53f43e43).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_3 : verifiedNodes 0xffffffffcccccccc target 7 group711_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1094], .cut 189 [1061], .cut 81 [2053, 1094], .cut 9 [2053, 1094], .cut 8 [2053, 1094], .cut 29 [2049], .cut 41 [2053, 1094]] (by decide +kernel)

def nodeState716 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group716_0States : List Position := (readCodes 6 0x371071370270170070).map (stepNumber 0xffffffffcccccccc nodeState716)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group716_0 : verifiedNodes 0xffffffffcccccccc target 6 group716_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 56 [1061, 1062], .cut 8 [2053, 1094], .cut 8 [1061, 1060], .cut 35 [1061], .cut 36 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound716 : excluded 0xffffffffcccccccc target 7 nodeState716 :=
  joinSelected (ps := (group716_0States ++ [])) (codes := (readCodes 36 0xb2ea6c823823a6c824823823863a6e087087a6e4d80870874d88230870879234dc9267972dc78f78f2dc000907907000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group716_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group711_4States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_4 : verifiedNodes 0xffffffffcccccccc target 7 group711_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053, 1094]] (by decide +kernel)

def nodeState717 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group717_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState717)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group717_0 : verifiedNodes 0xffffffffcccccccc target 6 group717_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [1061, 1062]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound717 : excluded 0xffffffffcccccccc target 7 nodeState717 :=
  joinSelected (ps := (group717_0States ++ [])) (codes := (readCodes 31 0xb2e824823823863823a2ba2b8234d80870874d808728f28f0878230870879237971d878f78f1d8907b0fb0f907000)) (by decide) (by decide) (by decide +kernel) (verified_append group717_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group711_5States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_5 : verifiedNodes 0xffffffffcccccccc target 7 group711_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2049], .cut 155 [1061], .cut 120 [1061], .cut 29 [2049], .cut 26 [2053, 1094], .cut 27 [5, 1094], .cut 46 [1061]] (by decide +kernel)

def nodeState718 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group718_0States : List Position := (readCodes 3 0x361061160).map (stepNumber 0xffffffffcccccccc nodeState718)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group718_0 : verifiedNodes 0xffffffffcccccccc target 6 group718_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061, 3169], .cut 35 [2117, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound718 : excluded 0xffffffffcccccccc target 7 nodeState718 :=
  joinSelected (ps := (group718_0States ++ [])) (codes := (readCodes 23 0x9268248238238638239279278230874dc7977974dc1d878f78f1d8000907907000000)) (by decide) (by decide) (by decide +kernel) (verified_append group718_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
