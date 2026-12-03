import RowSlice0242

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState42 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group42_0States : List Position := (readCodes 1 0x362).map (stepNumber 0xffffffffcccccccc nodeState42)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group42_0 : verifiedNodes 0xffffffffcccccccc target 5 group42_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [3141, 2181]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound42 : excluded 0xffffffffcccccccc target 6 nodeState42 :=
  joinSelected (ps := (group42_0States ++ [])) (codes := (readCodes 42 0x3cf1c73cf1c78241c78231c78232dca2b2dc1c778f1c71d71d878f78f1d878f92782378f0000870870c708728f28f0870879278230870977972dc2ab2dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group42_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group41_1States : List Position := (readCodes 24 0xb65765b63663863463063b53853a43943b62662862462b52752352552852a42942b32732).map (stepNumber 0xffffffffcccccccc nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_1 : verifiedNodes 0xffffffffcccccccc target 6 group41_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1061], .cut 6 [133, 1120, 1094], .cut 24 [133, 1120, 1094], .cut 25 [133, 1120, 1094], .cut 26 [133, 1120, 1094], .cut 27 [133, 1120, 3142], .cut 30 [3141], .cut 30 [3141], .cut 30 [3141], .cut 6 [2, 166, 1152], .cut 45 [133, 1120], .cut 6 [2050, 166, 1152], .cut 13 [3141, 1061], .cut 24 [133, 1120, 1094], .cut 25 [133, 1120, 1094], .cut 33 [2, 1061], .cut 33 [3074, 1061], .cut 23 [133], .cut 49 [1092], .cut 45 [133, 1120], .cut 6 [2050, 166, 1152], .cut 13 [3141, 1061], .cut 1 [2052, 166, 1152], .cut 15 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound41 : excluded 0xffffffffcccccccc target 7 nodeState41 :=
  joinSelected (ps := (group41_0States ++ ([nodeState42] ++ (group41_1States ++ [])))) (codes := (readCodes 174 0x29cc74a7a8748232dc2dc823a7a823c742dc2dc8649268248231c71c78239268238641c71c70002dc1d878f00078f78f2dc78f0000000000001c71c778f92678f78f1c71c70009261d778f82378f00092792700082382378f92778f0002dc2dc0870000870872dc0870000003dc0000000000871c70870870000870001c70c70878230870009279270008238230879270870000000974dc0000dc7972dc7977970007974dc2dc2dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977970007874dc78f7874dc0004dc79778f78f7970870874dc28f08f4dc08708779728f2874f42dc2dc0a3a7a0a30a32dc2dc4f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group41_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState42] from ⟨nodeBound42, True.intro⟩) (verified_append group41_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group2_6States : List Position := (readCodes 5 0xc32f61e61a61d61).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_6 : verifiedNodes 0xffffffffcccccccc target 7 group2_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1092], .cut 15 [133, 1120], .cut 15 [133, 1120], .cut 34 [133, 1120], .cut 50 [133, 1120]] (by decide +kernel)

def nodeState43 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group43_0States : List Position := (readCodes 11 0x65354254154054342042351051350050).map (stepNumber 0xffffffffcccccccc nodeState43)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group43_0 : verifiedNodes 0xffffffffcccccccc target 6 group43_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [133, 1120], .cut 9 [133, 1120], .cut 3 [68, 166, 1152], .cut 13 [3141], .cut 3 [67, 1124], .cut 4 [3139, 1124], .cut 3 [], .cut 8 [133, 1120], .cut 4 [], .cut 3 [2115], .cut 1 [133, 1120]] (by decide +kernel)

def nodeState44 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound44 : excluded 0xffffffffcccccccc target 6 nodeState44 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c73cf1c73cf92782382392708728f0879277977974dc82b8232dc2dc833d17d170a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound43 : excluded 0xffffffffcccccccc target 7 nodeState43 :=
  joinSelected (ps := (group43_0States ++ ([nodeState44] ++ []))) (codes := (readCodes 57 0x8241c78231c71c73cf1c73cf8230008230001c77a01c77a082392782392700000000000069c0870870c708792782308728f4971c73cf1c73cf4dc82b8234dc7970004dc4dc0000874dc0002dc2dc0000000a30a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group43_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState44] from ⟨nodeBound44, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group2_7States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_7 : verifiedNodes 0xffffffffcccccccc target 7 group2_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1120]] (by decide +kernel)

def nodeState45 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group45_0States : List Position := (readCodes 5 0x353252152331031).map (stepNumber 0xffffffffcccccccc nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_0 : verifiedNodes 0xffffffffcccccccc target 6 group45_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [68, 166, 1152], .cut 6 [3139, 166, 1152], .cut 4 [3139, 1124], .cut 3 [2115, 3172], .cut 52 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound45 : excluded 0xffffffffcccccccc target 7 nodeState45 :=
  joinSelected (ps := (group45_0States ++ [])) (codes := (readCodes 52 0x8241c78231c71c77a01c77a082392782392769c0870870c708792782308749769c1c769c1c7a2b823a2b82300028f1c73c71c71cf797a2b8237977970000007974dc0002dc2dc0000a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group45_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group2_8States : List Position := (readCodes 3 0x542c42442).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_8 : verifiedNodes 0xffffffffcccccccc target 7 group2_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [67], .cut 50 [133, 1120], .cut 4 [1091]] (by decide +kernel)

def nodeState46 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0xfff0fff0ccccccc, 0x3333333300000000, 0x5555555544444444], 1152657617735961804, 71777214291247308, 1085102592520670412, 1)

def group46_0States : List Position := (readCodes 8 0x65354353342351051350050).map (stepNumber 0xffffffffcccccccc nodeState46)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group46_0 : verifiedNodes 0xffffffffcccccccc target 6 group46_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [3141], .cut 9 [133, 1120], .cut 53 [133, 1120], .cut 13 [3141], .cut 4 [3139, 1124], .cut 5 [2115], .cut 3 [2115], .cut 1 [133, 1120]] (by decide +kernel)

def nodeState47 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x5555555544444444], 922126094231719116, 1152657617735961804, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound47 : excluded 0xffffffffcccccccc target 6 nodeState47 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c77a01c77a09278238239270878230879277977974dc82b8232dc2dc833d17d170a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound46 : excluded 0xffffffffcccccccc target 7 nodeState46 :=
  joinSelected (ps := (group46_0States ++ ([nodeState47] ++ []))) (codes := (readCodes 50 0x8241c78231c71c77a01c77a08230008230001c77a01c77a082392782392700069c0870870c70879278230870004971c73c71c71cf4dc82b8234dc7970004dc0002dc2dc0000000a30a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group46_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState47] from ⟨nodeBound47, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group2_9States : List Position := (readCodes 3 0x742e42642).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_9 : verifiedNodes 0xffffffffcccccccc target 7 group2_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2115], .cut 8 [133, 1120], .cut 4 [3139]] (by decide +kernel)

def nodeState48 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cc00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1080880403444714496, 71777214291247308, 1085102592520670412, 3)

end Rowsffffffffcccccccch11

end SixInput128114
