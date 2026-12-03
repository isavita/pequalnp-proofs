import RowSlice0284

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState313 : Position := ([0xcccc, 0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group313_0States : List Position := (readCodes 1 0x110).map (stepNumber 0xffffffffcccccccc nodeState313)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group313_0 : verifiedNodes 0xffffffffcccccccc target 6 group313_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112]] (by decide +kernel)

def nodeState314 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group314_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState314)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group314_0 : verifiedNodes 0xffffffffcccccccc target 5 group314_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 73 [133, 1094], .cut 62 [133, 1094]] (by decide +kernel)

def nodeState315 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound315 : excluded 0xffffffffcccccccc target 5 nodeState315 :=
  joinSelected (ps := []) (codes := (readCodes 35 0x91869c9179174e34a39171c71c749849869c4d87ab4a39174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d87971d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound314 : excluded 0xffffffffcccccccc target 6 nodeState314 :=
  joinSelected (ps := (group314_0States ++ ([nodeState315] ++ []))) (codes := (readCodes 57 0xd1869cd17d17863823d17d1782349869c4d8bab823d174d8d1749c7977974dc4dc7977974dc7974dcd177977974dc4d8797a1c69c00069ca5c000000a5c917917a5cd178584d8a5c4d885c797b97797b8fd17907907)) (by decide) (by decide) (by decide +kernel) (verified_append group314_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState315] from ⟨nodeBound315, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group313_1States : List Position := (readCodes 3 0x262162161).map (stepNumber 0xffffffffcccccccc nodeState313)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group313_1 : verifiedNodes 0xffffffffcccccccc target 6 group313_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 3174], .cut 73 [133], .cut 62 [133]] (by decide +kernel)

def nodeState316 : Position := ([0xcccc, 0x8c8c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound316 : excluded 0xffffffffcccccccc target 6 nodeState316 :=
  joinSelected (ps := []) (codes := (readCodes 39 0x93683491791769c82391791782349849869c4d87ab4d891782391749c7977974dc4dc7977974dc79782b9177977974dc4d879769c4a369c4e31d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound313 : excluded 0xffffffffcccccccc target 7 nodeState313 :=
  joinSelected (ps := (group313_0States ++ ([nodeState314] ++ (group313_1States ++ ([nodeState316] ++ []))))) (codes := (readCodes 75 0x926824d17d1769c823d17d1782349869c4d8bab4d8d17823d1749c7977974dc4dc7977974dc79782bd177977974dc4d8797a3a69c00069ca7a000000a7a917917823d178664d88664d87a7797b9779769c4b369c4f30000004d88664d88664dc7974dc7974b3a7a4a34a3b8f0a3000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group313_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState314] from ⟨nodeBound314, True.intro⟩) (verified_append group313_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState316] from ⟨nodeBound316, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group301_3States : List Position := (readCodes 4 0x562162462761).map (stepNumber 0xffffffffcccccccc nodeState301)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group301_3 : verifiedNodes 0xffffffffcccccccc target 7 group301_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [133], .cut 6 [133, 37], .cut 34 [133], .cut 34 [133]] (by decide +kernel)

def nodeState317 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5050ffff4040cccc, 0x5555555544444444], 5787406992930819276, 281470681795788, 5787213826776645696, 1)

def group317_0States : List Position := (readCodes 2 0x176365).map (stepNumber 0xffffffffcccccccc nodeState317)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group317_0 : verifiedNodes 0xffffffffcccccccc target 6 group317_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 2085], .cut 1 [133, 3107, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound317 : excluded 0xffffffffcccccccc target 7 nodeState317 :=
  joinSelected (ps := (group317_0States ++ [])) (codes := (readCodes 55 0xa3a69c00069c1c700082469c82369c833823823c2382392792782349869c4d84d88668664d80874d88668234d849c7977974dc4dc7977974dc4dc7977974dc79782b8237977974dc4d87974b3a7a4a34a31d8)) (by decide) (by decide) (by decide +kernel) (verified_append group317_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group301_4States : List Position := (readCodes 16 0xb76776765665565465964564763663563463762a62662262).map (stepNumber 0xffffffffcccccccc nodeState301)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group301_4 : verifiedNodes 0xffffffffcccccccc target 7 group301_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 2085], .cut 6 [133, 2085], .cut 113 [3074], .cut 34 [133], .cut 8 [133], .cut 77 [133], .cut 8 [133], .cut 55 [133], .cut 1 [133, 1059], .cut 27 [133], .cut 64 [133], .cut 16 [100, 3106], .cut 64 [133], .cut 64 [133, 3107], .cut 26 [133], .cut 1 [133, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound301 : excluded 0xffffffffcccccccc target 8 nodeState301 :=
  joinSelected (ps := (group301_0States ++ ([nodeState302] ++ (group301_1States ++ ([nodeState305] ++ (group301_2States ++ ([nodeState306] ++ ([nodeState311] ++ ([nodeState313] ++ (group301_3States ++ ([nodeState317] ++ (group301_4States ++ [])))))))))))) (codes := (readCodes 78 0x1c7864e3a82482369c69c823e3a82386469c69c8230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dca7a000a7a000000000000000000a7a000a7a4b30004b30000000000000000004b30004b3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group301_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState302] from ⟨nodeBound302, True.intro⟩) (verified_append group301_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState305] from ⟨nodeBound305, True.intro⟩) (verified_append group301_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState306] from ⟨nodeBound306, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState311] from ⟨nodeBound311, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState313] from ⟨nodeBound313, True.intro⟩) (verified_append group301_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState317] from ⟨nodeBound317, True.intro⟩) (verified_append group301_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))

def group1_11States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_11 : verifiedNodes 0xffffffffcccccccc target 8 group1_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [133], .cut 66 [133], .cut 64 [133], .cut 64 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffffcccccccc target 9 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState74] ++ (group1_2States ++ ([nodeState200] ++ ([nodeState211] ++ ([nodeState225] ++ ([nodeState230] ++ (group1_3States ++ ([nodeState252] ++ (group1_4States ++ ([nodeState261] ++ (group1_5States ++ ([nodeState271] ++ (group1_6States ++ ([nodeState280] ++ (group1_7States ++ ([nodeState284] ++ (group1_8States ++ ([nodeState288] ++ (group1_9States ++ ([nodeState295] ++ (group1_10States ++ ([nodeState301] ++ (group1_11States ++ []))))))))))))))))))))))))))) (codes := (readCodes 284 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f287000a7a1c71c700000069c69c0000001c71c7000a7a69c69c000000823823000a7ac33833000a7a823823000000c33c23000000087087000a7a497497000a7a087087000000497497000a7aba7ba7000000797797000000ba7ba7000a7a7977970004f41c71c70004b39269260004b31c71c70004f4926fa0000000000d170000000870870004b38668660004b30870870000008668660006bb7977970004b3ba7f970004b37977970006bbba7ba70004b30004b3000000a7aa7a0000000004a30000001c71c700000069c69c0000001c71c700000069c69c00000000000000000008708700000049749700000008708700000049749700000000000000000079779700000000000000000079779700000000078f000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState74] from ⟨nodeBound74, True.intro⟩) (verified_append group1_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState200] from ⟨nodeBound200, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState211] from ⟨nodeBound211, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState225] from ⟨nodeBound225, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState230] from ⟨nodeBound230, True.intro⟩) (verified_append group1_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState252] from ⟨nodeBound252, True.intro⟩) (verified_append group1_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState261] from ⟨nodeBound261, True.intro⟩) (verified_append group1_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState271] from ⟨nodeBound271, True.intro⟩) (verified_append group1_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState280] from ⟨nodeBound280, True.intro⟩) (verified_append group1_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState284] from ⟨nodeBound284, True.intro⟩) (verified_append group1_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState288] from ⟨nodeBound288, True.intro⟩) (verified_append group1_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState295] from ⟨nodeBound295, True.intro⟩) (verified_append group1_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState301] from ⟨nodeBound301, True.intro⟩) (verified_append group1_11 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
