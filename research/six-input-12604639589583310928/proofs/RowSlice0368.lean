import RowSlice0367

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group767_4States : List Position := (readCodes 5 0x552c52452f51751).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_4 : verifiedNodes 0xffffffffcccccccc target 7 group767_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1061], .cut 34 [1061, 2145], .cut 8 [1061], .cut 8 [1061, 3107], .cut 77 [1061]] (by decide +kernel)

def nodeState773 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group773_0States : List Position := (readCodes 5 0x376176365372352).map (stepNumber 0xffffffffcccccccc nodeState773)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group773_0 : verifiedNodes 0xffffffffcccccccc target 6 group773_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1061], .cut 77 [1061, 1059], .cut 8 [1061], .cut 1 [1061, 3107, 1093], .cut 26 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound773 : excluded 0xffffffffcccccccc target 7 nodeState773 :=
  joinSelected (ps := (group773_0States ++ [])) (codes := (readCodes 45 0x69c00069c1c700069c82369c863a2b823823a2b82392792782349869c4d8a6e4d84d8a6e0878234d84d892700079779769c4dc0007972dc78f78f2dc3ee9079073ee)) (by decide) (by decide) (by decide +kernel) (verified_append group773_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group767_5States : List Position := (readCodes 3 0x752e52652).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_5 : verifiedNodes 0xffffffffcccccccc target 7 group767_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 184 [1061, 3107], .cut 55 [1061]] (by decide +kernel)

def nodeState774 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5000500040004000, 0x5050505040404040, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group774_0States : List Position := (readCodes 3 0x154153172).map (stepNumber 0xffffffffcccccccc nodeState774)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group774_0 : verifiedNodes 0xffffffffcccccccc target 6 group774_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1061, 1059], .cut 27 [1061, 2148], .cut 9 [3074, 1094]] (by decide +kernel)

def nodeState775 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x233323338ccc8ccc, 0x5050505040404040, 0x5555555544444444], 2536409719452241100, 3689348817318890700, 5764695485038215168, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound775 : excluded 0xffffffffcccccccc target 6 nodeState775 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c769c82369c8638239279278238234d84d89277977974dca2378f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group774_1States : List Position := (readCodes 2 0x375365).map (stepNumber 0xffffffffcccccccc nodeState774)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group774_1 : verifiedNodes 0xffffffffcccccccc target 6 group774_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 26 [3, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound774 : excluded 0xffffffffcccccccc target 7 nodeState774 :=
  joinSelected (ps := (group774_0States ++ ([nodeState775] ++ (group774_1States ++ [])))) (codes := (readCodes 37 0x1c700000069c82369c86382392792782382300000082349869c4d80870008234d84d892749c49c0004dc7971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group774_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState775] from ⟨nodeBound775, True.intro⟩) (verified_append group774_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group767_6States : List Position := (readCodes 20 0xf65b65765f64e64664d64c64464f54754e54654d54554c54454d53953553).map (stepNumber 0xffffffffcccccccc nodeState767)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group767_6 : verifiedNodes 0xffffffffcccccccc target 7 group767_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 1059], .cut 27 [1061], .cut 27 [1061], .cut 29 [3074], .cut 29 [3074], .cut 120 [1061], .cut 59 [1061], .cut 29 [3074], .cut 29 [3074], .cut 72 [1061], .cut 18 [1061], .cut 29 [3074], .cut 29 [3074], .cut 36 [1061, 1121], .cut 29 [3074], .cut 29 [3074], .cut 18 [1061], .cut 26 [1061], .cut 1 [2, 1094], .cut 26 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound767 : excluded 0xffffffffcccccccc target 8 nodeState767 :=
  joinSelected (ps := (group767_0States ++ ([nodeState768] ++ (group767_1States ++ ([nodeState769] ++ ([nodeState770] ++ (group767_2States ++ ([nodeState771] ++ (group767_3States ++ ([nodeState772] ++ (group767_4States ++ ([nodeState773] ++ (group767_5States ++ ([nodeState774] ++ (group767_6States ++ []))))))))))))))) (codes := (readCodes 88 0x1c700086469c69c00082300082300082369c69c0008640008630008230008230009270009270009270009270008230008230000000000870004dc0004dc0007970007970007970007970004dc0004dc0001d80001d800078f00078f00078f00078f0001d80001d80001e60001e60009070009070009070009070001e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group767_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState768] from ⟨nodeBound768, True.intro⟩) (verified_append group767_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState769] from ⟨nodeBound769, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState770] from ⟨nodeBound770, True.intro⟩) (verified_append group767_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState771] from ⟨nodeBound771, True.intro⟩) (verified_append group767_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState772] from ⟨nodeBound772, True.intro⟩) (verified_append group767_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState773] from ⟨nodeBound773, True.intro⟩) (verified_append group767_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState774] from ⟨nodeBound774, True.intro⟩) (verified_append group767_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))

def group689_9States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_9 : verifiedNodes 0xffffffffcccccccc target 8 group689_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 36 [1061], .cut 29 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound689 : excluded 0xffffffffcccccccc target 9 nodeState689 :=
  joinSelected (ps := (group689_0States ++ ([nodeState690] ++ (group689_1States ++ ([nodeState711] ++ ([nodeState719] ++ (group689_2States ++ ([nodeState730] ++ (group689_3States ++ ([nodeState735] ++ (group689_4States ++ ([nodeState742] ++ (group689_5States ++ ([nodeState752] ++ (group689_6States ++ ([nodeState754] ++ (group689_7States ++ ([nodeState757] ++ (group689_8States ++ ([nodeState766] ++ ([nodeState767] ++ (group689_9States ++ [])))))))))))))))))))))) (codes := (readCodes 180 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c7000bab823823000087927087000087823087000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0001e61c71c70009079269070009071c71c70001e6926d18000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group689_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState690] from ⟨nodeBound690, True.intro⟩) (verified_append group689_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState711] from ⟨nodeBound711, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState719] from ⟨nodeBound719, True.intro⟩) (verified_append group689_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState730] from ⟨nodeBound730, True.intro⟩) (verified_append group689_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState735] from ⟨nodeBound735, True.intro⟩) (verified_append group689_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState742] from ⟨nodeBound742, True.intro⟩) (verified_append group689_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState752] from ⟨nodeBound752, True.intro⟩) (verified_append group689_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState754] from ⟨nodeBound754, True.intro⟩) (verified_append group689_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState757] from ⟨nodeBound757, True.intro⟩) (verified_append group689_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState766] from ⟨nodeBound766, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState767] from ⟨nodeBound767, True.intro⟩) (verified_append group689_9 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
