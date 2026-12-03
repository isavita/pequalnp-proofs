import RowSlice0278

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound276 : excluded 0xffffffffcccccccc target 7 nodeState276 :=
  joinSelected (ps := (group276_0States ++ ([nodeState277] ++ (group276_1States ++ [])))) (codes := (readCodes 78 0x7a0c74a3a83482369c69c823a3a823c7469c69c8239268239271c71c79279269268231c71c74d869c49882600049882669c69c4d80004d80000000874dc1c71c77973cf3c77971c71c74dc3cf1cf4a31c71c70009269260001c71c74a39264a30001c71c778f92678f78f1c71c70009261d7)) (by decide) (by decide) (by decide +kernel) (verified_append group276_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState277] from ⟨nodeBound277, True.intro⟩) (verified_append group276_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState279 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group279_0States : List Position := (readCodes 5 0x375251151350050).map (stepNumber 0xffffffffcccccccc nodeState279)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group279_0 : verifiedNodes 0xffffffffcccccccc target 6 group279_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [1028], .cut 33 [3074, 1061], .cut 120 [133, 2209], .cut 73 [133], .cut 26 [133, 2085]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound279 : excluded 0xffffffffcccccccc target 7 nodeState279 :=
  joinSelected (ps := (group279_0States ++ [])) (codes := (readCodes 32 0x69c0001c7874823823c648248238238638239279278234d88668664d80874dc7977974dc4a30000004a300078f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append group279_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group271_3States : List Position := (readCodes 19 0xf65b65765f64e64664d64c64464f54e54d54c54f63e63663d63c63463).map (stepNumber 0xffffffffcccccccc nodeState271)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group271_3 : verifiedNodes 0xffffffffcccccccc target 7 group271_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 35], .cut 45 [133], .cut 27 [133, 3109], .cut 6 [133, 2083], .cut 45 [133], .cut 45 [133], .cut 64 [133, 1061], .cut 66 [133, 1061], .cut 64 [133, 1061], .cut 64 [133, 1061], .cut 48 [133], .cut 48 [133, 1061], .cut 48 [133, 1061], .cut 48 [133], .cut 48 [133, 1061], .cut 16 [100, 1060], .cut 1 [133, 2085], .cut 15 [133], .cut 15 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound271 : excluded 0xffffffffcccccccc target 8 nodeState271 :=
  joinSelected (ps := (group271_0States ++ ([nodeState272] ++ (group271_1States ++ ([nodeState274] ++ (group271_2States ++ ([nodeState276] ++ ([nodeState279] ++ (group271_3States ++ []))))))))) (codes := (readCodes 168 0x69c000c74a7a874000823000823000823a7a823000c74000c640008649268240008231c71c70008239268230008641c71c70004d8a7a4d8000087000087000087a7a0870004d80004d80004d80004d80000871c70870000870000870004d81c70c70000878230870008669278660008668238230000879270870004dc0004dc000797a7a7970007970007970004dca7a4dc0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870004f40004f40004a3a7a4a30004a30004a30004f4a7a4e40000000001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group271_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState272] from ⟨nodeBound272, True.intro⟩) (verified_append group271_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState274] from ⟨nodeBound274, True.intro⟩) (verified_append group271_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState276] from ⟨nodeBound276, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState279] from ⟨nodeBound279, True.intro⟩) (verified_append group271_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group1_6States : List Position := (readCodes 5 0xc43f62e62a62d62).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_6 : verifiedNodes 0xffffffffcccccccc target 8 group1_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [], .cut 15 [133], .cut 15 [133], .cut 34 [133], .cut 50 [133]] (by decide +kernel)

def nodeState280 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group280_0States : List Position := (readCodes 25 0x652552852452052b51751351651551851451051b50750350a50650250950550150850450050).map (stepNumber 0xffffffffcccccccc nodeState280)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group280_0 : verifiedNodes 0xffffffffcccccccc target 7 group280_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 53 [131], .cut 4 [133], .cut 125 [1091], .cut 4 [1091], .cut 5 [1091], .cut 4 [1091], .cut 4 [], .cut 4 [133], .cut 4 [1091], .cut 78 [], .cut 5 [1091], .cut 78 [], .cut 51 [133], .cut 51 [133], .cut 78 [133], .cut 9 [133], .cut 69 [133], .cut 9 [133], .cut 9 [133], .cut 55 [133], .cut 3 [133, 101], .cut 3 [133, 101], .cut 102 [133], .cut 13 [133], .cut 3 [133, 2149]] (by decide +kernel)

def group280_1States : List Position := (readCodes 15 0x965865465065b54754a73973b53753b43643b52752352).map (stepNumber 0xffffffffcccccccc nodeState280)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group280_1 : verifiedNodes 0xffffffffcccccccc target 7 group280_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [133], .cut 13 [133], .cut 55 [133], .cut 8 [133], .cut 38 [133], .cut 1 [133, 3172], .cut 38 [133], .cut 77 [133], .cut 56 [133, 1124], .cut 1 [133, 2148], .cut 8 [133], .cut 1 [133], .cut 1 [133, 1124], .cut 1 [133], .cut 1 [133, 1124]] (by decide +kernel)

def nodeState281 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group281_0States : List Position := (readCodes 11 0x741541841b40740340a40940540140840).map (stepNumber 0xffffffffcccccccc nodeState281)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group281_0 : verifiedNodes 0xffffffffcccccccc target 6 group281_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 125 [1091, 2112], .cut 4 [1091, 2112], .cut 5 [1091, 2112], .cut 4 [1091, 2112], .cut 4 [1091, 2112], .cut 51 [2082], .cut 5 [1091, 2112], .cut 51 [2082], .cut 51 [133, 2115], .cut 9 [133], .cut 9 [133, 1094]] (by decide +kernel)

def nodeState282 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094016970752, 3435973836, 922126094231669964, 3)

def nodeState283 : Position := ([0xcccc, 0xffffff00cccccc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group283_0States : List Position := (readCodes 1 0x342).map (stepNumber 0xffffffffcccccccc nodeState283)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group283_0 : verifiedNodes 0xffffffffcccccccc target 4 group283_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [133, 1157, 135, 1190, 2208]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound283 : excluded 0xffffffffcccccccc target 5 nodeState283 :=
  joinSelected (ps := (group283_0States ++ [])) (codes := (readCodes 38 0x4980870870c71c73c71c71cf08708f0878174e31c74a31c70000874a30878231c749c1c74dc0874dc08769779779791785c4dc6a34a34dc78f)) (by decide) (by decide) (by decide +kernel) (verified_append group283_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group282_0States : List Position := (readCodes 2 0x353131).map (stepNumber 0xffffffffcccccccc nodeState282)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group282_0 : verifiedNodes 0xffffffffcccccccc target 5 group282_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3236, 1124, 2144], .cut 25 [133, 102, 1157, 2176]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound282 : excluded 0xffffffffcccccccc target 6 nodeState282 :=
  joinSelected (ps := ([nodeState283] ++ (group282_0States ++ []))) (codes := (readCodes 58 0x4980870870c71c73cf1c73cf08728f087c174f31c74b31c70000874b30878231c73cf1c73cf0874dc087287797797d17c5c4dc6b34b34dc1c769c1c769c087497087497a7ad179179174a34a30004b387a4dc0004dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState283] from ⟨nodeBound283, True.intro⟩) (verified_append group282_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group281_1States : List Position := (readCodes 2 0xa42942).map (stepNumber 0xffffffffcccccccc nodeState281)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group281_1 : verifiedNodes 0xffffffffcccccccc target 6 group281_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 126 [65], .cut 60 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound281 : excluded 0xffffffffcccccccc target 7 nodeState281 :=
  joinSelected (ps := (group281_0States ++ ([nodeState282] ++ (group281_1States ++ [])))) (codes := (readCodes 72 0x8641c71c78233cf3cf8231c71c78643cf3cf92708708782386628f823087087927866866c7a8237974dca2b7974dc8234dcc7aa2b82ba7a823823000c33c23000823823a7ac33833000000d174b3823d174b30004b3000823823000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group281_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState282] from ⟨nodeBound282, True.intro⟩) (verified_append group281_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
