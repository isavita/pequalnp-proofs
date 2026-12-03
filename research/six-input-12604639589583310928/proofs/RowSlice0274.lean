import RowSlice0273

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState248 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group248_0States : List Position := (readCodes 1 0x60).map (stepNumber 0xffffffffcccccccc nodeState248)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group248_0 : verifiedNodes 0xffffffffcccccccc target 6 group248_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1061]] (by decide +kernel)

def nodeState249 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x550055004400cccc, 0x5555555544444444], 6124988952853138636, 52428, 6124988952853103616, 1)

def group249_0States : List Position := (readCodes 2 0x252121).map (stepNumber 0xffffffffcccccccc nodeState249)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group249_0 : verifiedNodes 0xffffffffcccccccc target 5 group249_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [1061, 166, 1184], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound249 : excluded 0xffffffffcccccccc target 6 nodeState249 :=
  joinSelected (ps := (group249_0States ++ [])) (codes := (readCodes 81 0x1c769c1c79261c78231c7863823a2ba2b8234980870870c74970870874978230870879231c73c71c71cf4dc0007977978234dc4dca6408708f0872871c778f1c7d261d878f78fa7a82378f78fc2308749708768f78778700078f1c7b0f1c7d18907907b0fd17b8f087866087a0fb07b07d17b0f78fb0f78f917)) (by decide) (by decide) (by decide +kernel) (verified_append group249_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group248_1States : List Position := (readCodes 6 0x262162261161360260).map (stepNumber 0xffffffffcccccccc nodeState248)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group248_1 : verifiedNodes 0xffffffffcccccccc target 6 group248_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [128, 1094], .cut 4 [1061, 3108], .cut 9 [133, 1094], .cut 112 [133, 1094], .cut 34 [133, 1094], .cut 3 [133, 2085, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound248 : excluded 0xffffffffcccccccc target 7 nodeState248 :=
  joinSelected (ps := (group248_0States ++ ([nodeState249] ++ (group248_1States ++ [])))) (codes := (readCodes 34 0x3cf1c78231c7863823a2ba2b8234980870870c708728f28f087823087087923797a7a000000a7ad17000000d17000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group248_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState249] from ⟨nodeBound249, True.intro⟩) (verified_append group248_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group230_7States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_7 : verifiedNodes 0xffffffffcccccccc target 7 group230_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [129], .cut 67 [1061], .cut 29 [129], .cut 29 [129], .cut 26 [133, 1094], .cut 27 [133, 1094], .cut 47 [1060]] (by decide +kernel)

def nodeState250 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group250_0States : List Position := (readCodes 1 0x60).map (stepNumber 0xffffffffcccccccc nodeState250)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group250_0 : verifiedNodes 0xffffffffcccccccc target 6 group250_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [1061]] (by decide +kernel)

def nodeState251 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x505050504040cccc, 0x5555555544444444], 5787213826776681676, 52428, 5787213826776645696, 1)

def group251_0States : List Position := (readCodes 1 0x50).map (stepNumber 0xffffffffcccccccc nodeState251)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group251_0 : verifiedNodes 0xffffffffcccccccc target 5 group251_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound251 : excluded 0xffffffffcccccccc target 6 nodeState251 :=
  joinSelected (ps := (group251_0States ++ [])) (codes := (readCodes 81 0x1c769c1c769c1c78231c78638239279278234980870870c74d80870874978230870879271c73c71c71cf4dc7977974dc823797797a2308708f0872871c778f1c71d71d878f78fa7a82378f78fc2308709708778f787787ba778f1c79071c7e1c1e6907907000b8f087866087907b0790790790fd07907907917)) (by decide) (by decide) (by decide +kernel) (verified_append group251_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group250_1States : List Position := (readCodes 6 0x262162361061360260).map (stepNumber 0xffffffffcccccccc nodeState250)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group250_1 : verifiedNodes 0xffffffffcccccccc target 6 group250_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133, 1094], .cut 33 [1061, 3107], .cut 62 [133, 1094], .cut 72 [133, 1094], .cut 34 [133, 1094], .cut 6 [133, 2085, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound250 : excluded 0xffffffffcccccccc target 7 nodeState250 :=
  joinSelected (ps := (group250_0States ++ ([nodeState251] ++ (group250_1States ++ [])))) (codes := (readCodes 26 0x1c769c82369c8638239279278230874dc7977974dca7a000000a7a000d17d17000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group250_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState251] from ⟨nodeBound251, True.intro⟩) (verified_append group250_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group230_8States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_8 : verifiedNodes 0xffffffffcccccccc target 7 group230_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [129], .cut 36 [133, 1094], .cut 29 [129], .cut 74 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound230 : excluded 0xffffffffcccccccc target 8 nodeState230 :=
  joinSelected (ps := (group230_0States ++ ([nodeState231] ++ ([nodeState235] ++ (group230_1States ++ ([nodeState236] ++ (group230_2States ++ ([nodeState239] ++ (group230_3States ++ ([nodeState242] ++ (group230_4States ++ ([nodeState244] ++ (group230_5States ++ ([nodeState246] ++ (group230_6States ++ ([nodeState248] ++ (group230_7States ++ ([nodeState250] ++ (group230_8States ++ []))))))))))))))))))) (codes := (readCodes 184 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c7000bab823823000087927087000087823087000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f287000a7a1c71c700000069c69c0000001c71c7000a7a69c69c000000823823000a7ac33833000a7a823823000000c33c23000000087087000a7a497497000a7a087087000000497497000a7aba7ba7000000797797000000ba7ba7000a7a7977970000001c71c7000d17926d17000d171c71c7000000926d180000000004b3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group230_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState231] from ⟨nodeBound231, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState235] from ⟨nodeBound235, True.intro⟩) (verified_append group230_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState236] from ⟨nodeBound236, True.intro⟩) (verified_append group230_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState239] from ⟨nodeBound239, True.intro⟩) (verified_append group230_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState242] from ⟨nodeBound242, True.intro⟩) (verified_append group230_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState244] from ⟨nodeBound244, True.intro⟩) (verified_append group230_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState246] from ⟨nodeBound246, True.intro⟩) (verified_append group230_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState248] from ⟨nodeBound248, True.intro⟩) (verified_append group230_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState250] from ⟨nodeBound250, True.intro⟩) (verified_append group230_8 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))

def group1_3States : List Position := (readCodes 2 0xd51951).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffffffffcccccccc target 8 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100], .cut 16 [100]] (by decide +kernel)

def nodeState252 : Position := ([0xcccc, 0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group252_0States : List Position := (readCodes 25 0xa41941841b31731331a31931531131831b21721b10710310a10610210910510110810410010).map (stepNumber 0xffffffffcccccccc nodeState252)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group252_0 : verifiedNodes 0xffffffffcccccccc target 7 group252_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5], .cut 2 [4], .cut 34 [5], .cut 34 [133], .cut 34 [133], .cut 15 [5], .cut 36 [128], .cut 2 [2052], .cut 15 [5], .cut 7 [4], .cut 34 [133], .cut 34 [5], .cut 35 [133], .cut 1 [133, 2086], .cut 2 [4], .cut 34 [133], .cut 0 [5], .cut 34 [133], .cut 34 [133], .cut 2 [2052], .cut 62 [133], .cut 2 [2052], .cut 8 [133], .cut 10 [], .cut 69 [133]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
