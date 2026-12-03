import RowSlice0057

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound97 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState97 :=
  joinSelected (ps := []) (codes := (readCodes 50 0x91869c9179174f34b39179174b349869c4d87bb4e89174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d87971d878f78f1d81d878f78f1d878f9179079073dc7877871d878f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound96 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState96 :=
  joinSelected (ps := ([nodeState97] ++ [])) (codes := (readCodes 74 0x92669c92769cc73c33927927c3349869c4d8fbbc334d84d892749c7977974dc4dc7977974dc7974dc4dc7977974dc4d87971d878f78f1d81d878f78f1d878f1d81d878f3dc7877871d878f69cb8fb8fe1c1e6b8fb8f1e6b8f1e6907907b8f4f64d8b8fb87b87797b8f78fb8f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState97] from ⟨nodeBound97, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group95_0States : List Position := (readCodes 2 0x361160).map (stepNumber 0xfffff0f0ccccc0c0 nodeState95)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group95_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group95_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [1028], .cut 2 [3073]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound95 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState95 :=
  joinSelected (ps := ([nodeState96] ++ (group95_0States ++ []))) (codes := (readCodes 74 0x926c3469c92769cc33927927c3349869c4d8fbb4d8927c334d849c7977974dc4dc7977974dc797c7a9277977974dc4d87971d878f78f1d81d878f78f1d878fc3392778f3dc7877871d878f69cb8fb8fe3a00069ce3a69ce3a0000004d8c764d8c764dc7974dc7971d878f1d878f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState96] from ⟨nodeBound96, True.intro⟩) (verified_append group95_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

def group91_2States : List Position := (readCodes 25 0xd54554c54454d53953553f52752e52652d52552c52452f51751e51651d51551c51451f50750).map (stepNumber 0xfffff0f0ccccc0c0 nodeState91)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group91_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group91_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [3073], .cut 1 [3], .cut 0 [3074], .cut 7 [], .cut 30 [], .cut 1 [2051], .cut 0 [3074], .cut 7 [], .cut 7 [1], .cut 5 [], .cut 5 [3073], .cut 23 [], .cut 23 [], .cut 5 [], .cut 5 [3073], .cut 18 [], .cut 18 [], .cut 1 [1025], .cut 22 [], .cut 22 [], .cut 1 [], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073]] (by decide +kernel)

def group91_3States : List Position := (readCodes 11 0xf65b65765f64e64d64c64f54754e54654).map (stepNumber 0xfffff0f0ccccc0c0 nodeState91)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group91_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group91_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073], .cut 1 [3073], .cut 14 [], .cut 1 [1], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound91 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState91 :=
  joinSelected (ps := (group91_0States ++ ([nodeState92] ++ (group91_1States ++ ([nodeState95] ++ (group91_2States ++ (group91_3States ++ []))))))) (codes := (readCodes 88 0x1c7000c74e3ac3400092769c69c000927e3a927000c7469c69c000c33000c33000927000927000927000927000c33000c330000000004970004dc0004dc0007970007970007970007970004dc0004dc0001d80001d800078f00078f00078f00078f0001d80001d80001e80001e8000b8f000b8f000b8f000b8f0001e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group91_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState92] from ⟨nodeBound92, True.intro⟩) (verified_append group91_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState95] from ⟨nodeBound95, True.intro⟩) (verified_append group91_2 (verified_append group91_3 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro)))))))

def group0_11States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_11 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xfffff0f0ccccc0c0 target 9 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ ([nodeState36] ++ ([nodeState51] ++ (group0_1States ++ ([nodeState54] ++ (group0_2States ++ ([nodeState56] ++ (group0_3States ++ ([nodeState62] ++ (group0_4States ++ ([nodeState73] ++ (group0_5States ++ ([nodeState75] ++ (group0_6States ++ ([nodeState76] ++ (group0_7States ++ ([nodeState77] ++ (group0_8States ++ ([nodeState86] ++ (group0_9States ++ ([nodeState89] ++ (group0_10States ++ ([nodeState91] ++ (group0_11States ++ [])))))))))))))))))))))))))) (codes := (readCodes 216 0xc749269260009271c71c7000927926926000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c76927927000c76c33c330004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb6970001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f92778f000000c33c3300000092792700078fc3378f00000000048700078fba77870001d87977870001d8ba71d800078f79778f0001e81c71c7000b8f926b8f000b8f1c71c70001e8926fa0000000000907000b8f497b8f0004b3c764b30004b3497497000b8fc76b8f000b8f797b870001e8ba7b870001e8797797000b8fba7b8f0004b378f78f000b8f000b8f000b8f78f78f0004b30004b3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState36] from ⟨nodeBound36, True.intro⟩) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState51] from ⟨nodeBound51, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState54] from ⟨nodeBound54, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState56] from ⟨nodeBound56, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState62] from ⟨nodeBound62, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState73] from ⟨nodeBound73, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState75] from ⟨nodeBound75, True.intro⟩) (verified_append group0_6 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState76] from ⟨nodeBound76, True.intro⟩) (verified_append group0_7 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState77] from ⟨nodeBound77, True.intro⟩) (verified_append group0_8 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState86] from ⟨nodeBound86, True.intro⟩) (verified_append group0_9 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState89] from ⟨nodeBound89, True.intro⟩) (verified_append group0_10 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [nodeState91] from ⟨nodeBound91, True.intro⟩) (verified_append group0_11 (show verifiedNodes 0xfffff0f0ccccc0c0 target 8 [] from True.intro))))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfffff0f0ccccc0c0 target 10 :=
  certifiedStarts (mask := 0xaeeca0e088c04040) (flip := true) (pts := points 0x51135010440c8080) (states := [[0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsfffff0f0ccccc0c0h10

lemma f_fffff0f0ccccc0c0_10 : LowU true 0xfffff0f0ccccc0c0 target 10 := Rowsfffff0f0ccccc0c0h10.result

end SixInput128114
