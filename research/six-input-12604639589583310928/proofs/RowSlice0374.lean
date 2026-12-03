import RowSlice0373

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group790_3States : List Position := (readCodes 7 0x441f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_3 : verifiedNodes 0xffffffffcccccccc target 7 group790_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5, 1120], .cut 3 [5, 1120], .cut 6 [5, 1120], .cut 13 [5, 3168], .cut 6 [5, 1120], .cut 6 [5, 1120], .cut 33 [68]] (by decide +kernel)

def nodeState807 : Position := ([0xcccccccc, 0xf0f00004c4c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 16557098945612, 281470681795788, 1085102593598573644, 0)

def group807_0States : List Position := (readCodes 7 0x252152371171351331131).map (stepNumber 0xffffffffcccccccc nodeState807)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group807_0 : verifiedNodes 0xffffffffcccccccc target 6 group807_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [5, 1120], .cut 3 [5, 1120], .cut 34 [3140], .cut 6 [5, 1120], .cut 33 [5, 1120], .cut 13 [5, 3168, 2054], .cut 33 [68, 2149]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound807 : excluded 0xffffffffcccccccc target 7 nodeState807 :=
  joinSelected (ps := (group807_0States ++ [])) (codes := (readCodes 70 0x82469c82369c69c7a069c92682392782392769c0870870c70879278230874d849c7977974dc79782b823797ba7797797ba708708f0872871d869c9261d81d8c338231d81d800000000069c00069c82392782392700008749708749700079700079778f1e80a30a31e8)) (by decide) (by decide) (by decide +kernel) (verified_append group807_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_4States : List Position := (readCodes 3 0x641d41541).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_4 : verifiedNodes 0xffffffffcccccccc target 7 group790_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1092], .cut 13 [5, 3168], .cut 33 [2116]] (by decide +kernel)

def nodeState808 : Position := ([0xcccccccc, 0xf0f000008080, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 264913582850176, 281470681795788, 1085102593598573644, 2)

def group808_0States : List Position := (readCodes 3 0x352151141).map (stepNumber 0xffffffffcccccccc nodeState808)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group808_0 : verifiedNodes 0xffffffffcccccccc target 6 group808_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1092], .cut 34 [1092], .cut 13 [5, 3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound808 : excluded 0xffffffffcccccccc target 7 nodeState808 :=
  joinSelected (ps := (group808_0States ++ [])) (codes := (readCodes 65 0x82469c82369c69c7a069c92682392782392769c0870870c70879278230874d849c7977974dc79782b823797ba7797797ba708708f08728729c78f78f2dc78f83382378f00092669c92669c927823927823000000ba7797ba77971d80a31e81e80a3)) (by decide) (by decide) (by decide +kernel) (verified_append group808_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_5States : List Position := (readCodes 1 0x741).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_5 : verifiedNodes 0xffffffffcccccccc target 7 group790_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3140]] (by decide +kernel)

def nodeState809 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f00004c4c0000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085086036499628032, 281470681795788, 1085102593598573644, 3)

def group809_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState809)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group809_0 : verifiedNodes 0xffffffffcccccccc target 6 group809_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [68]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound809 : excluded 0xffffffffcccccccc target 7 nodeState809 :=
  joinSelected (ps := (group809_0States ++ [])) (codes := (readCodes 67 0x82469c82369c1c71c769c92682392782392769c0870870c708792782308786669c92669c926c33823c3382300049708749708749c7977974dc79782b823797ba7797797ba708708f087287ba7797797ba71d869c9261d81d8c338231d878f0a34b34b30a3)) (by decide) (by decide) (by decide +kernel) (verified_append group809_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_6States : List Position := (readCodes 9 0xc32f61e61d61c61f51e51d51c51).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_6 : verifiedNodes 0xffffffffcccccccc target 7 group790_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [5, 1120], .cut 48 [5, 1120], .cut 19 [5, 1120], .cut 48 [5, 1120], .cut 33 [5, 1120], .cut 73 [], .cut 15 [5, 1120], .cut 34 [5, 1120], .cut 50 [5, 1120]] (by decide +kernel)

def nodeState810 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group810_0States : List Position := (readCodes 7 0x65354254154054342042).map (stepNumber 0xffffffffcccccccc nodeState810)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group810_0 : verifiedNodes 0xffffffffcccccccc target 6 group810_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 68 [3], .cut 8 [], .cut 8 [5, 1120], .cut 51 [5], .cut 8 [], .cut 1 [5, 1120]] (by decide +kernel)

def nodeState811 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound811 : excluded 0xffffffffcccccccc target 6 nodeState811 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x69c82369c82492782382392708728f0879277977974dc82b78f1d81d878f1e60a30a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound810 : excluded 0xffffffffcccccccc target 7 nodeState810 :=
  joinSelected (ps := (group810_0States ++ ([nodeState811] ++ []))) (codes := (readCodes 57 0x82469c82369c69cb2e69cb2e8230008230001c71c769c92682392782392700000000000069c0870870c708792782308728f4d849c49c9264dc4dc82b8234dc7970004dc4dc0000874dc78f1d81d878f3f00a30a33f0)) (by decide) (by decide) (by decide +kernel) (verified_append group810_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState811] from ⟨nodeBound811, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group790_7States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_7 : verifiedNodes 0xffffffffcccccccc target 7 group790_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1120]] (by decide +kernel)

def nodeState812 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group812_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState812)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group812_0 : verifiedNodes 0xffffffffcccccccc target 6 group812_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 52 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound812 : excluded 0xffffffffcccccccc target 7 nodeState812 :=
  joinSelected (ps := (group812_0States ++ [])) (codes := (readCodes 52 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d869c92669c926a2b823a2b82300028f92679779769c797a2b823797ba7797797ba74dc78f2dc2dc78f0a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group812_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_8States : List Position := (readCodes 3 0x542c42442).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_8 : verifiedNodes 0xffffffffcccccccc target 7 group790_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 50 [5, 1120], .cut 55 []] (by decide +kernel)

def nodeState813 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0xfff0fff4ccc4ccc, 0x3333333300000000, 0x5555555544444444], 1152657618809670860, 71777214291247308, 1085102593598573644, 1)

def group813_0States : List Position := (readCodes 4 0x65354353342).map (stepNumber 0xffffffffcccccccc nodeState813)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group813_0 : verifiedNodes 0xffffffffcccccccc target 6 group813_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 62 [2115], .cut 8 [], .cut 1 [5, 1120]] (by decide +kernel)

def nodeState814 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc4ccc4ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x5555555544444444], 922126095305428172, 1152657618809670860, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound814 : excluded 0xffffffffcccccccc target 6 nodeState814 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x69c82369c82492782382392708782308792782379779782b3e078f78f3e01e60a30a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
