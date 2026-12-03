import RowSlice0277

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState271 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group271_0States : List Position := (readCodes 10 0xc32f61761e61d61561c61f60b60760).map (stepNumber 0xffffffffcccccccc nodeState271)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group271_0 : verifiedNodes 0xffffffffcccccccc target 7 group271_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3076], .cut 34 [3205], .cut 45 [133], .cut 34 [133], .cut 36 [133], .cut 36 [133, 2209], .cut 0 [1028], .cut 36 [133], .cut 74 [1028], .cut 50 [133, 1061]] (by decide +kernel)

def nodeState272 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group272_0States : List Position := (readCodes 6 0x54172341041240140).map (stepNumber 0xffffffffcccccccc nodeState272)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group272_0 : verifiedNodes 0xffffffffcccccccc target 6 group272_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1091, 1061], .cut 4 [1028], .cut 51 [133, 1061], .cut 9 [133, 1061], .cut 45 [133, 1124], .cut 1 [133, 1061]] (by decide +kernel)

def nodeState273 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group273_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState273)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group273_0 : verifiedNodes 0xffffffffcccccccc target 5 group273_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1091, 2112, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound273 : excluded 0xffffffffcccccccc target 6 nodeState273 :=
  joinSelected (ps := (group273_0States ++ [])) (codes := (readCodes 25 0x69cc648238238741c73cf1c73cf08728f0878667977974dc82b9179174a382378f82300078f)) (by decide) (by decide) (by decide +kernel) (verified_append group273_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group272_1States : List Position := (readCodes 2 0x274074).map (stepNumber 0xffffffffcccccccc nodeState272)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group272_1 : verifiedNodes 0xffffffffcccccccc target 6 group272_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [133], .cut 27 [133, 3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound272 : excluded 0xffffffffcccccccc target 7 nodeState272 :=
  joinSelected (ps := (group272_0States ++ ([nodeState273] ++ (group272_1States ++ [])))) (codes := (readCodes 57 0x69c874823823c648241c78231c7a7a000a7a0001c73cf1c73cf8230008230004d80870874d84d80870870c708786682308728f4dc87a0004dc1c73cf1c73cf4dc82b8234dc7970874dc0004a34a300078f00000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group272_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState273] from ⟨nodeBound273, True.intro⟩) (verified_append group272_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group271_1States : List Position := (readCodes 14 0xe62d62562c62f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState271)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group271_1 : verifiedNodes 0xffffffffcccccccc target 7 group271_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1061], .cut 95 [133], .cut 1 [133, 1061], .cut 1 [133, 1061], .cut 40 [133, 1061], .cut 1 [133, 1061], .cut 41 [133, 1061], .cut 96 [133], .cut 56 [133, 1061], .cut 97 [133], .cut 98 [133, 1061], .cut 45 [133], .cut 45 [133], .cut 56 [133, 1061]] (by decide +kernel)

def nodeState274 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group274_0States : List Position := (readCodes 9 0x563653453952552751551750550).map (stepNumber 0xffffffffcccccccc nodeState274)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group274_0 : verifiedNodes 0xffffffffcccccccc target 6 group274_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1061, 3077], .cut 4 [133, 3108], .cut 36 [133, 3206], .cut 36 [133, 1158], .cut 56 [133, 1061], .cut 45 [133], .cut 99 [133], .cut 99 [133], .cut 27 [133, 3109, 1029]] (by decide +kernel)

def nodeState275 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500ff004400cc00], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound275 : excluded 0xffffffffcccccccc target 6 nodeState275 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c73cf3cf1c782369ca2b69c8231c79261c70871c73cf1c73cf1c79261c74a31c778f1c71d7)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group274_1States : List Position := (readCodes 4 0xa65965654454).map (stepNumber 0xffffffffcccccccc nodeState274)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group274_1 : verifiedNodes 0xffffffffcccccccc target 6 group274_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133], .cut 1 [133], .cut 3 [133, 1061], .cut 3 [133, 2085]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound274 : excluded 0xffffffffcccccccc target 7 nodeState274 :=
  joinSelected (ps := (group274_0States ++ ([nodeState275] ++ (group274_1States ++ [])))) (codes := (readCodes 99 0xa7a3cf3cf0001c71c70003cf3cfa7a1c71c78649268248231c71c78239268238641c71c7823a7a823a2b000a2ba2ba7aa2b8230008234d80004980871c70870870000874d81c70c7087a7a08728f00028f28fa7a28f0870000870878230878669278668668238230879270870000007974a30004a36aba7a6ab6ab0006ab4a3a7a4a31d80001d878fa7a78f78f00078f1d8a7a1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group274_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState275] from ⟨nodeBound275, True.intro⟩) (verified_append group274_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group271_2States : List Position := (readCodes 9 0xe53d53553c53f43e43d43c43f62).map (stepNumber 0xffffffffcccccccc nodeState271)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group271_2 : verifiedNodes 0xffffffffcccccccc target 7 group271_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133], .cut 24 [133, 1061], .cut 24 [133, 1061], .cut 25 [133, 1061], .cut 24 [133, 1061], .cut 26 [133, 1061], .cut 27 [133, 3109], .cut 27 [133, 3109], .cut 101 [133]] (by decide +kernel)

def nodeState276 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group276_0States : List Position := (readCodes 3 0x951b50850).map (stepNumber 0xffffffffcccccccc nodeState276)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group276_0 : verifiedNodes 0xffffffffcccccccc target 6 group276_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [3074, 1061], .cut 33 [3074, 1061], .cut 59 [133, 2209]] (by decide +kernel)

def nodeState277 : Position := ([0xcccc, 0x8c8c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 2358021260, 3435973836, 5787213826776645696, 2)

def group277_0States : List Position := (readCodes 1 0x110).map (stepNumber 0xffffffffcccccccc nodeState277)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group277_0 : verifiedNodes 0xffffffffcccccccc target 5 group277_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112]] (by decide +kernel)

def nodeState278 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound278 : excluded 0xffffffffcccccccc target 5 nodeState278 :=
  joinSelected (ps := []) (codes := (readCodes 38 0x91869c9179174e34a39171c71c749849869c4d87ab4a39174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d879778f917907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound277 : excluded 0xffffffffcccccccc target 6 nodeState277 :=
  joinSelected (ps := (group277_0States ++ ([nodeState278] ++ []))) (codes := (readCodes 52 0x93683491791769c82391791782349849869c4d87ab4d891782391749c7977974dc4dc7977974dc79782b9177977974dc4d879769c4a369c4e31c70004d84a34d88264dc7974dc79778f0a300078f)) (by decide) (by decide) (by decide +kernel) (verified_append group277_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState278] from ⟨nodeBound278, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group276_1States : List Position := (readCodes 6 0xb65765663463953553).map (stepNumber 0xffffffffcccccccc nodeState276)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group276_1 : verifiedNodes 0xffffffffcccccccc target 6 group276_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1061, 1092], .cut 27 [133, 3109], .cut 6 [133, 35, 3140], .cut 6 [133, 2083, 3140], .cut 26 [133, 2085], .cut 15 [133, 35]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
