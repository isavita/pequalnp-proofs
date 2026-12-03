import RowSlice0370

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState789 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group789_0States : List Position := (readCodes 8 0x363263163063362062260160).map (stepNumber 0xffffffffcccccccc nodeState789)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group789_0 : verifiedNodes 0xffffffffcccccccc target 6 group789_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1120], .cut 62 [], .cut 8 [5, 1152], .cut 77 [1125], .cut 9 [3074], .cut 26 [1027], .cut 26 [2051], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound789 : excluded 0xffffffffcccccccc target 7 nodeState789 :=
  joinSelected (ps := (group789_0States ++ [])) (codes := (readCodes 26 0x1c78248238238638239279278230870000000000000007977970001d878f78f1d80a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group789_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group777_7States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_7 : verifiedNodes 0xffffffffcccccccc target 7 group777_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [5, 1152], .cut 66 [5, 1152], .cut 64 [5, 1152], .cut 64 [5, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound777 : excluded 0xffffffffcccccccc target 8 nodeState777 :=
  joinSelected (ps := (group777_0States ++ ([nodeState778] ++ (group777_1States ++ (group777_2States ++ ([nodeState782] ++ (group777_3States ++ ([nodeState784] ++ (group777_4States ++ ([nodeState786] ++ (group777_5States ++ ([nodeState788] ++ (group777_6States ++ ([nodeState789] ++ (group777_7States ++ []))))))))))))))) (codes := (readCodes 312 0x8649268240008231c71c70008239268230008641c71c70004d8e3a4980000871c7087000087e3a0870004d81c70c70000878230870008669278660008668238230000879270870000001c71c7000000b2e3cf0000001c71c7000000b2eb2e000000823823000000a2ba2b000000823823000000a2ba2b000000087087000000babbab000000087087000000babbab0000001c71c7000797b2e7970007971c71c7000000b2e1cf000797823797000000a2ba2b000000823823000797a2b79700079708708700000028f08f00000008708700079728f2870000000004dc0001d81c71c700078fd3678f00078f1c71c70001d8d361d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f4974870002dc0002dc00078f00078f00078f00078f0002dc0002dc00078f0007870001d87977870001d80001d800078f79778f0000e41c71c70000a39260a30000a31c71c70000e4926fa00000000009070001e80870870000a38660a30000a30870870001e88661e40002ec000b8f0000a3000b8f0000a30000a30002ec0002ec0002ec7977970000a30000a30000a37977970002ec0002a30004b378f78f0000a3a7a0a30000a378f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group777_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState778] from ⟨nodeBound778, True.intro⟩) (verified_append group777_1 (verified_append group777_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState782] from ⟨nodeBound782, True.intro⟩) (verified_append group777_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState784] from ⟨nodeBound784, True.intro⟩) (verified_append group777_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState786] from ⟨nodeBound786, True.intro⟩) (verified_append group777_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState788] from ⟨nodeBound788, True.intro⟩) (verified_append group777_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState789] from ⟨nodeBound789, True.intro⟩) (verified_append group777_7 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))

def group776_1States : List Position := (readCodes 7 0xc40840f30b30e30a30d30).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_1 : verifiedNodes 0xffffffffcccccccc target 8 group776_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [], .cut 69 [], .cut 62 [], .cut 8 [], .cut 163 [5], .cut 26 [], .cut 26 [5]] (by decide +kernel)

def nodeState790 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def nodeState791 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group791_0States : List Position := (readCodes 6 0x350250150050330130).map (stepNumber 0xffffffffcccccccc nodeState791)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group791_0 : verifiedNodes 0xffffffffcccccccc target 6 group791_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [5, 1120], .cut 3 [5, 1120], .cut 27 [133], .cut 27 [1093], .cut 27 [], .cut 0 [3141]] (by decide +kernel)

def nodeState792 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x333333330000cccc, 0x5555555544444444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group792_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState792)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group792_0 : verifiedNodes 0xffffffffcccccccc target 5 group792_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [68, 166, 1120], .cut 34 [3140, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound792 : excluded 0xffffffffcccccccc target 6 nodeState792 :=
  joinSelected (ps := (group792_0States ++ [])) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c0870870c74970870874974d849c7977974dc79782b823797ba7797797ba708708f08728792669c92669c78f78f823c23000a7aa7a000087497087497ba7797ba779769c92669cfa00a30a31e68239079074b31e60874b30878077971e67973e64b31e64a34a3)) (by decide) (by decide) (by decide +kernel) (verified_append group792_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group791_1States : List Position := (readCodes 4 0x351051370170).map (stepNumber 0xffffffffcccccccc nodeState791)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group791_1 : verifiedNodes 0xffffffffcccccccc target 6 group791_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [5, 1120], .cut 33 [5, 1120], .cut 12 [133, 38], .cut 1 [133, 3174]] (by decide +kernel)

def nodeState793 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group793_0States : List Position := (readCodes 1 0x341).map (stepNumber 0xffffffffcccccccc nodeState793)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group793_0 : verifiedNodes 0xffffffffcccccccc target 5 group793_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 3173, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound793 : excluded 0xffffffffcccccccc target 6 nodeState793 :=
  joinSelected (ps := (group793_0States ++ [])) (codes := (readCodes 58 0xd18823d18fa01c71c7d17d18823d17d1792769c0870870c78230870879274d8d18797797f18823797797a23d17797797ba708708f087287918918926d18823a5ca5c4a3000d1791791708749708749785c797ba77970a3)) (by decide) (by decide) (by decide +kernel) (verified_append group793_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group791_2States : List Position := (readCodes 2 0x352052).map (stepNumber 0xffffffffcccccccc nodeState791)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group791_2 : verifiedNodes 0xffffffffcccccccc target 6 group791_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133, 101], .cut 34 [133, 3173]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound791 : excluded 0xffffffffcccccccc target 7 nodeState791 :=
  joinSelected (ps := (group791_0States ++ ([nodeState792] ++ (group791_1States ++ ([nodeState793] ++ (group791_2States ++ [])))))) (codes := (readCodes 96 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d849c7977974dc79782b823797ba7797797ba708708f08728792669c92669c823833823c23000a7aa7a000087497087497ba7797ba779769c92669cfa00000004b34b30000874b30877bb797ba7797ba74b3a7a4a300069c00069c00000000000000008749708749700079700079778f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group791_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState792] from ⟨nodeBound792, True.intro⟩) (verified_append group791_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState793] from ⟨nodeBound793, True.intro⟩) (verified_append group791_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group790_0States : List Position := (readCodes 10 0xd30c30430f20e20d20c20f10e10d10).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_0 : verifiedNodes 0xffffffffcccccccc target 7 group790_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [5, 1120], .cut 0 [5, 1120], .cut 2 [5, 1120], .cut 8 [5, 1120], .cut 9 [5, 1120], .cut 136 [], .cut 11 [5, 1120], .cut 12 [5, 1120], .cut 12 [5, 1120], .cut 27 [1093]] (by decide +kernel)

def nodeState794 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

end Rowsffffffffcccccccch11

end SixInput128114
