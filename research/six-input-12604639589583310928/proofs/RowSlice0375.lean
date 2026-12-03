import RowSlice0374

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound813 : excluded 0xffffffffcccccccc target 7 nodeState813 :=
  joinSelected (ps := (group813_0States ++ ([nodeState814] ++ []))) (codes := (readCodes 50 0x82469c82369c69cb2e69cb2e8230008230001c71c769c92682392782392700069c0870870c70879278230870004d849c7977974dc79782b823797ba70007973e078f78f3e03f00a30a33f0)) (by decide) (by decide) (by decide +kernel) (verified_append group813_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState814] from ⟨nodeBound814, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group790_9States : List Position := (readCodes 3 0x742e42642).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_9 : verifiedNodes 0xffffffffcccccccc target 7 group790_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [5, 1120], .cut 55 []] (by decide +kernel)

def nodeState815 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f004c004c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1080880404518423552, 71777214291247308, 1085102593598573644, 3)

def group815_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState815)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group815_0 : verifiedNodes 0xffffffffcccccccc target 6 group815_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound815 : excluded 0xffffffffcccccccc target 7 nodeState815 :=
  joinSelected (ps := (group815_0States ++ [])) (codes := (readCodes 51 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d869c92669c926a2b823a2b82300028f08728f08792669c92669c823a2b823b277971d878f78f1d80a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group815_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_10States : List Position := (readCodes 5 0xc62f52e52d52c52).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_10 : verifiedNodes 0xffffffffcccccccc target 7 group790_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1120], .cut 1 [5, 1120], .cut 40 [5, 1120], .cut 1 [5, 1120], .cut 41 [5, 1120]] (by decide +kernel)

def nodeState816 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group816_0States : List Position := (readCodes 8 0x374274174074164373073363).map (stepNumber 0xffffffffcccccccc nodeState816)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group816_0 : verifiedNodes 0xffffffffcccccccc target 6 group816_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 3108], .cut 54 [5, 1120], .cut 27 [1093], .cut 1 [1027, 1059], .cut 54 [5], .cut 8 [1026], .cut 56 [2050], .cut 27 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound816 : excluded 0xffffffffcccccccc target 7 nodeState816 :=
  joinSelected (ps := (group816_0States ++ [])) (codes := (readCodes 45 0x69ca6c823823a6c8248238238630000000000001c71c70009268239278239270000870870000000870870c70879278230874d84dc9267972dc78f78f2dc2ec0a30a32ec)) (by decide) (by decide) (by decide +kernel) (verified_append group816_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_11States : List Position := (readCodes 1 0xe62).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_11 : verifiedNodes 0xffffffffcccccccc target 7 group790_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5, 1120]] (by decide +kernel)

def nodeState817 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group817_0States : List Position := (readCodes 6 0x174364264164064373).map (stepNumber 0xffffffffcccccccc nodeState817)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group817_0 : verifiedNodes 0xffffffffcccccccc target 6 group817_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 1060], .cut 9 [3], .cut 8 [1026], .cut 41 [2050], .cut 9 [], .cut 1 [3075, 1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound817 : excluded 0xffffffffcccccccc target 7 nodeState817 :=
  joinSelected (ps := (group817_0States ++ [])) (codes := (readCodes 43 0x69c824823823863823a2ba2b8231c71c70009260000000000008239278239270000870870c708728f28f0870879278230874d87971d878f78f1d80a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group817_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_12States : List Position := (readCodes 24 0x864f54b54e54a54d54954c54854f63b63e63d63c63863f53e53a53d53953c53f43b43743).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_12 : verifiedNodes 0xffffffffcccccccc target 7 group790_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 62 [], .cut 62 [], .cut 24 [5, 1120], .cut 24 [5, 1120], .cut 24 [5, 1120], .cut 25 [5, 1120], .cut 25 [5, 1120], .cut 24 [5, 1120], .cut 26 [5, 1120], .cut 26 [5, 1120], .cut 27 [1093], .cut 27 [1093], .cut 27 [1093], .cut 27 [1093], .cut 1 [65], .cut 24 [5, 1120], .cut 24 [5, 1120], .cut 24 [5, 1120], .cut 25 [5, 1120], .cut 25 [5, 1120], .cut 1 [2113], .cut 24 [5, 1120], .cut 26 [5]] (by decide +kernel)

def nodeState818 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 361700865251492932, 1085102593598573644, 6148914690950186052, 0)

def group818_0States : List Position := (readCodes 5 0x375175353243043).map (stepNumber 0xffffffffcccccccc nodeState818)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group818_0 : verifiedNodes 0xffffffffcccccccc target 6 group818_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2, 38, 1152], .cut 26 [5, 1120], .cut 1 [2050], .cut 26 [5, 1059], .cut 26 [5, 3110]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound818 : excluded 0xffffffffcccccccc target 7 nodeState818 :=
  joinSelected (ps := (group818_0States ++ [])) (codes := (readCodes 28 0x86482382386400092600069c8238648238640000870000004dc7977974dc1d878f78f1d80e40a30a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group818_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_13States : List Position := (readCodes 10 0xf65e65d65c65f64b64e64a64d64964).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_13 : verifiedNodes 0xffffffffcccccccc target 7 group790_13States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1026], .cut 27 [1093], .cut 1 [2050], .cut 27 [1093], .cut 36 [1093], .cut 27 [1093], .cut 64 [5, 1120], .cut 66 [5, 1120], .cut 64 [5, 1120], .cut 64 [5, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound790 : excluded 0xffffffffcccccccc target 8 nodeState790 :=
  joinSelected (ps := ([nodeState791] ++ (group790_0States ++ ([nodeState794] ++ ([nodeState799] ++ ([nodeState802] ++ (group790_1States ++ ([nodeState803] ++ ([nodeState804] ++ (group790_2States ++ ([nodeState805] ++ (group790_3States ++ ([nodeState807] ++ (group790_4States ++ ([nodeState808] ++ (group790_5States ++ ([nodeState809] ++ (group790_6States ++ ([nodeState810] ++ (group790_7States ++ ([nodeState812] ++ (group790_8States ++ ([nodeState813] ++ (group790_9States ++ ([nodeState815] ++ (group790_10States ++ ([nodeState816] ++ (group790_11States ++ ([nodeState817] ++ (group790_12States ++ ([nodeState818] ++ (group790_13States ++ [])))))))))))))))))))))))))))))))) (codes := (readCodes 312 0x86492682400082369c69c00082392682300086469c69c00000069c1c70000009261c700000069c69c00000092692600000082382300000092792700000082382300000092792700000069c69c00008792608700008769c0870000009260c70000878230870000009279270000008238230000879270870000000004d80004dc92649c00079769c7970007979267970004dc69c4dc000797823797000c7aa2b82b000c7a823823000797a2b797000ba7000ba7000797000797000797000797000ba7000ba70007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078f69c78f00078f92678f0001d869c1d800078f82378f000a7ac33833000a7a82382300078fc3378f0001d80001d800078f00078f00078f00078f0001d80001d800078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000e469c69c0000a39260a30000a369c69c0000e4926fa00000000001e60001e8000b8f0000a3000b8f0000a30000a30001e80001e80001e80870870000a30000a30000a30870870001e80001e80002ab7977970000a3ba70a30000a37977970002abba72a30004b378f78f0000a3a7a0a30000a378f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState791] from ⟨nodeBound791, True.intro⟩) (verified_append group790_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState794] from ⟨nodeBound794, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState799] from ⟨nodeBound799, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState802] from ⟨nodeBound802, True.intro⟩) (verified_append group790_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState803] from ⟨nodeBound803, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState804] from ⟨nodeBound804, True.intro⟩) (verified_append group790_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState805] from ⟨nodeBound805, True.intro⟩) (verified_append group790_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState807] from ⟨nodeBound807, True.intro⟩) (verified_append group790_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState808] from ⟨nodeBound808, True.intro⟩) (verified_append group790_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState809] from ⟨nodeBound809, True.intro⟩) (verified_append group790_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState810] from ⟨nodeBound810, True.intro⟩) (verified_append group790_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState812] from ⟨nodeBound812, True.intro⟩) (verified_append group790_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState813] from ⟨nodeBound813, True.intro⟩) (verified_append group790_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState815] from ⟨nodeBound815, True.intro⟩) (verified_append group790_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState816] from ⟨nodeBound816, True.intro⟩) (verified_append group790_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState817] from ⟨nodeBound817, True.intro⟩) (verified_append group790_12 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState818] from ⟨nodeBound818, True.intro⟩) (verified_append group790_13 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
