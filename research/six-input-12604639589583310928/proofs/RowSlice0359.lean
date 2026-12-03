import RowSlice0358

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group723_1States : List Position := (readCodes 1 0x263).map (stepNumber 0xffffffffcccccccc nodeState723)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group723_1 : verifiedNodes 0xffffffffcccccccc target 6 group723_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1091, 1094]] (by decide +kernel)

def nodeState725 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555500000000, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound725 : excluded 0xffffffffcccccccc target 6 nodeState725 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x9261c73cf1c73cf86482382386408728f0879237977974dca2378f1d81d878f0e48231e6823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group723_2States : List Position := (readCodes 3 0x164064254).map (stepNumber 0xffffffffcccccccc nodeState723)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group723_2 : verifiedNodes 0xffffffffcccccccc target 6 group723_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061, 3110], .cut 9 [3077, 1094], .cut 9 [1061, 2148]] (by decide +kernel)

def nodeState726 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xaaa0aaa0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 768438411895508172, 1152657617735912652, 6148914689804861440, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound726 : excluded 0xffffffffcccccccc target 6 nodeState726 :=
  joinSelected (ps := []) (codes := (readCodes 28 0x1c78231c78641c73cf1c73cf86482386482308728f087bab7977974dcba778f1d81d878f9079071e6b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group723_3States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState723)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group723_3 : verifiedNodes 0xffffffffcccccccc target 6 group723_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound723 : excluded 0xffffffffcccccccc target 7 nodeState723 :=
  joinSelected (ps := (group723_0States ++ ([nodeState724] ++ (group723_1States ++ ([nodeState725] ++ (group723_2States ++ ([nodeState726] ++ (group723_3States ++ [])))))))) (codes := (readCodes 57 0x9261c78231c78648648238238641c73cf1c73cf0000000000008230008230004980870870c708700000008782308708792328f1c73cf1c73cf4dc0000004dc8234dc4dca237970874dc78f1d81d878f3ee1e61e63ee)) (by decide) (by decide) (by decide +kernel) (verified_append group723_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState724] from ⟨nodeBound724, True.intro⟩) (verified_append group723_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState725] from ⟨nodeBound725, True.intro⟩) (verified_append group723_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState726] from ⟨nodeBound726, True.intro⟩) (verified_append group723_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group719_3States : List Position := (readCodes 15 0xc62f52752e52652d52552c52452f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_3 : verifiedNodes 0xffffffffcccccccc target 7 group719_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 3110], .cut 189 [1061], .cut 81 [1061, 3110], .cut 9 [1061, 3110], .cut 8 [1061, 3110], .cut 137 [1061], .cut 41 [1061], .cut 41 [1061, 3110], .cut 9 [1061], .cut 72 [1061], .cut 41 [1061], .cut 56 [1061, 3110], .cut 9 [1061], .cut 9 [1061, 3110], .cut 41 [1061, 3110]] (by decide +kernel)

def nodeState727 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555500000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group727_0States : List Position := (readCodes 1 0x375).map (stepNumber 0xffffffffcccccccc nodeState727)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group727_0 : verifiedNodes 0xffffffffcccccccc target 6 group727_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound727 : excluded 0xffffffffcccccccc target 7 nodeState727 :=
  joinSelected (ps := (group727_0States ++ [])) (codes := (readCodes 42 0x3cf000926a6c823823a6c1c78231c7864864823823864a6e087087a6e4980870870c7087babbab0878230870879234dc1c77972dc78f78f2dc3ee1e61e63ee)) (by decide) (by decide) (by decide +kernel) (verified_append group727_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group719_4States : List Position := (readCodes 8 0xc53453f43e43d43c43f62e62).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_4 : verifiedNodes 0xffffffffcccccccc target 7 group719_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1061, 3110], .cut 154 [1061], .cut 29 [3073], .cut 155 [1061], .cut 120 [1061], .cut 28 [1061], .cut 26 [1061], .cut 26 [1061, 3110]] (by decide +kernel)

def nodeState728 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group728_0States : List Position := (readCodes 23 0x464064654454b63763b53853762662562462761661561461760a60660260960560460).map (stepNumber 0xffffffffcccccccc nodeState728)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group728_0 : verifiedNodes 0xffffffffcccccccc target 6 group728_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [69, 1094], .cut 36 [1061], .cut 36 [1061, 2150], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 36 [2117, 1094], .cut 36 [1061], .cut 2 [68, 1094], .cut 7 [1061, 2149], .cut 2 [2116, 1094], .cut 7 [1061, 101], .cut 8 [1061], .cut 9 [1061, 2148], .cut 8 [1061], .cut 9 [1061, 100], .cut 26 [1061, 3110, 1028], .cut 27 [1061, 2150], .cut 36 [1061, 1126], .cut 72 [1061], .cut 72 [1061], .cut 36 [1061, 2150], .cut 16 [36], .cut 16 [36]] (by decide +kernel)

def nodeState729 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x131313130c0c0c0c, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 1374463283805555724, 3689348817318890700, 6872316418219314188, 0)

def group729_0States : List Position := (readCodes 2 0x364140).map (stepNumber 0xffffffffcccccccc nodeState729)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group729_0 : verifiedNodes 0xffffffffcccccccc target 5 group729_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [1061, 3110, 1028], .cut 36 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound729 : excluded 0xffffffffcccccccc target 6 nodeState729 :=
  joinSelected (ps := (group729_0States ++ [])) (codes := (readCodes 25 0x1c769c69c1c700069c1c769c1c78238278239237974dc4dc79778f2dc2dc78f0a30a3000823)) (by decide) (by decide) (by decide +kernel) (verified_append group729_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group728_1States : List Position := (readCodes 9 0x765665565465b64764364664564).map (stepNumber 0xffffffffcccccccc nodeState728)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group728_1 : verifiedNodes 0xffffffffcccccccc target 6 group728_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061], .cut 24 [2117, 1094], .cut 36 [1061], .cut 36 [1061], .cut 36 [1061, 2150], .cut 26 [1061, 3110], .cut 1 [1061, 1059], .cut 26 [5, 1094], .cut 1 [2050, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound728 : excluded 0xffffffffcccccccc target 7 nodeState728 :=
  joinSelected (ps := (group728_0States ++ ([nodeState729] ++ (group728_1States ++ [])))) (codes := (readCodes 87 0x1c70001c769c00069c69c00069c1c70001c70000000008230008238230008230000000008641c71c78230008238231c71c786400086300000008700069c69cbab1c71c7bab69c69c0001c71c77970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f1e60001e60000000000000009071e6000907)) (by decide) (by decide) (by decide +kernel) (verified_append group728_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState729] from ⟨nodeBound729, True.intro⟩) (verified_append group728_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group719_5States : List Position := (readCodes 25 0xb65765f64e64664d64c64464f54754e54654d54554c54454f63e63d63c63f53753e53653d53).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_5 : verifiedNodes 0xffffffffcccccccc target 7 group719_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1061], .cut 26 [1061], .cut 72 [1061], .cut 72 [1061], .cut 72 [1061], .cut 26 [1061, 3110], .cut 27 [1061, 1062], .cut 46 [1061], .cut 18 [1061], .cut 1 [1, 1094], .cut 64 [1061, 3110], .cut 66 [1061, 1062], .cut 36 [1061], .cut 64 [1061], .cut 64 [1061, 3110], .cut 64 [1061, 3110], .cut 64 [1061, 3110], .cut 72 [1061], .cut 72 [1061], .cut 36 [1061], .cut 36 [1061], .cut 36 [1061], .cut 64 [1061, 3110], .cut 72 [1061], .cut 1 [5, 1094]] (by decide +kernel)

def group719_6States : List Position := (readCodes 1 0xf65).map (stepNumber 0xffffffffcccccccc nodeState719)

end Rowsffffffffcccccccch11

end SixInput128114
