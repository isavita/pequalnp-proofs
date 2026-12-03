import RowSlice0072

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffc0c0c0c0h9
def group0_4States : List Position := (readCodes 3 0xe54d54c54).map (stepNumber 0xffffffffc0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffffffc0c0c0c0 target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 18 [], .cut 6 []] (by decide +kernel)

def nodeState10 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x4444444440404040, 0x5555555540404040], 4919131752921841728, 3689348813882916864, 6148914690882814016, 3)

def group10_0States : List Position := (readCodes 20 0xb65765954554753653553453752652552452751651551451750650550450).map (stepNumber 0xffffffffc0c0c0c0 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 13 [], .cut 1 [2052], .cut 13 [], .cut 19 [], .cut 8 [], .cut 20 [], .cut 8 [], .cut 1 [], .cut 1 [3073], .cut 1 [], .cut 1 [3073], .cut 9 [], .cut 1 [1026], .cut 9 [], .cut 1 [3074], .cut 1 [1025], .cut 18 [], .cut 6 [], .cut 1 [1]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffffffc0c0c0c0 target 7 nodeState10 :=
  joinSelected (ps := (group10_0States ++ [])) (codes := (readCodes 54 0x1c7000000823866000866bab000babbab000bab866000866c7a000c7a797000797797000797c7a000c7a1d80001d878f00078f78f00078f1d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffffc0c0c0c0 target 8 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ ([nodeState2] ++ ([nodeState3] ++ (group0_1States ++ (group0_2States ++ ([nodeState4] ++ (group0_3States ++ ([nodeState8] ++ (group0_4States ++ ([nodeState10] ++ [])))))))))))) (codes := (readCodes 216 0x8649268240008231c71c70008239268230008641c71c7000866e3a826000bab1c71c7000babe3abab0008661c71c7000bab823823000866927866000866823823000bab927923000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b797000797866797000c7ababba3000c7a866866000797bab7970001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f86678f000a7ac76fab000a7a86686600078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0001e81c71c7000b8f926b8f000b8f1c71c70001e8926fa00000000009070000000001e4000b8f797b870001e8ba7b870001e8797797000b8fba7b8f00000078f78f000b8fa7ab8f000b8f78f78f000000a7aa7a)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [nodeState10] from ⟨nodeBound10, True.intro⟩) (show verifiedNodes 0xffffffffc0c0c0c0 target 7 [] from True.intro))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffffc0c0c0c0 target 9 :=
  certifiedStarts (mask := 0xaeecacec80c04040) (flip := true) (pts := points 0x5113531340008080) (states := [[0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555540404040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffffc0c0c0c0h9

lemma f_ffffffffc0c0c0c0_9 : LowU true 0xffffffffc0c0c0c0 target 9 := Rowsffffffffc0c0c0c0h9.result

end SixInput128114
