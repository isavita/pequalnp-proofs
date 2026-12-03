import RowSlice0220

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff88008800h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xff00ff0088008800,6), (0x3333ffff00000000,6), (0xaaaaffff00000000,6), (0xcfcfcfcf00000000,6), (0x6666666600000000,6), (0x7373737300000000,5), (0xfafafafa00000000,6), (0x4747474700000000,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_ff00ff0088008800_6,⟨f_3333ffff00000000_6,⟨f_aaaaffff00000000_6,⟨f_cfcfcfcf00000000_6,⟨f_6666666600000000_6,⟨f_7373737300000000_5,⟨f_fafafafa00000000_6,⟨f_4747474700000000_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff88008800 target 0xaeecacec88000000 (points 0x5113531300008800) = true := by decide +kernel
def nodeState0 : Position := ([0x88008800, 0xffff00008800, 0xff00ff00000000, 0xf0f0f0f08000800, 0x3333333300000000, 0x5555555500000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 16 0x540f30730e30d30530c30d20920520f10b10e10d10c10810).map (stepNumber 0xffffffff88008800 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff88008800 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xffff00008800, 0xff00ff00000000, 0xf0f0f0f08000800, 0x3333333300000000, 0x3333333388008800, 0x5555555500000000], 3689348816164653056, 2281736192, 3689348813882916864, 1)

def group1_0States : List Position := (readCodes 23 0xa54954a53953b43743732532741541731531a50950b40640840440040630430a10910).map (stepNumber 0xffffffff88008800 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff88008800 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 4 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff88008800 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 171 0x2ec926926000bb0bb0000926fa02ecbb0fa03ee926e1c000bb0e1c0009269263eebb03ee000000823866e3a826bab926826babe3abab866926866bab2ecbab8663f08668662ec866bab3f0babbab000bab8663ee866866000866bab3eebabc7a926926ba7b2eba7ba7926926c7ab2eb26ba7000ba7c7a2ec2ecc7a0002e4ba72ec2e4ba7000c5cc7a3eec5cc7a000c7aba73eeba7ba7866ba3c7ababba3c7a866866ba7baba662dc9262dc000d369360009269262dcd362dc0002ec2ec2dc0002dc2dc2ec2dc0000000002dc3ee2dca7a000a5ca7a3ee3ee2dc0002dc3e08662e02dcc762dc2dc8662dc3e0c763dc2dcba72dc000fb7fa7000ba7ba72dcfb72dc)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xffffffff88008800 target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 2 0x550d40).map (stepNumber 0xffffffff88008800 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff88008800 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState2 : Position := ([0xffff00008800, 0xff00ff00000000, 0xf0f0f0f08000800, 0x3333333300000000, 0x5555555500000000, 0x5555555588008800], 6148914692086597632, 2281736192, 6148914689804861440, 1)

def group2_0States : List Position := (readCodes 16 0xb54754753553743543751551741541650450a40940a10910).map (stepNumber 0xffffffff88008800 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffff88008800 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1028], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [1028], .cut 1 [1028], .cut 1 [1028], .cut 1 [1028], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffff88008800 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 171 0x9268640008648232ec8238230008238642ec864864000e1c823fa0e1c823000823864fa0fa08662ec866bab3f0babbab2ecbab8663f08668662eb866babfa0fa0bab2ebf9c866fa0f9cbab823823866927866866823823bab927923c7a000c7aba72ecba7ba70002e4c7a2ec2e4c7a0002e3ba7fa0fa0ba7000ba7c7afa0fa0ba7823823c7aa2b82bc7a823823ba7a2ba23ba7866ba3c7ababba3c7a866866ba7baba66a7a2ec2ec2dc0002dc2dc2ec2dca7a000a7a2dc2eb2dc000fa0ba00002eb2eb2dcfa02dc2dc8232dca7ac33833a7a8238232dcc332dc3e08662e02dcc762dc2dc8662dc3e0c763dc2dcba72dc000fb7fa7000ba7ba72dcfb72dc)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffffffff88008800 target 5 [] from True.intro))

def group0_2States : List Position := (readCodes 25 0xf32e32d32c32f51e51a51d51951c51f41e41d41c41f31e31d31c31f21e21a21d21921c21d50).map (stepNumber 0xffffffff88008800 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff88008800 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 20 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42).map (stepNumber 0xffffffff88008800 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff88008800 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 6 [], .cut 4 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff88008800 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ (group0_3States ++ []))))))) (codes := (readCodes 204 0x864926824000823bb0823000823926823000864bb0863000866e3a826000bab926826000babe3abab000866926866000bab823823000866927866000866823823000bab927923000c7a926926000ba7b2eba7000ba7926926000c7ab2eb26000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7866ba3000c7ababba3000c7a866866000ba7baba660002dc9262dc000000d369360000009269260002dcd362dc0002dc8232dc000a7ac33833000a7a8238230002dcc332dc0003e08662e00002dcc762dc0002dc8662dc0003e0c763dc0002dcba72dc000000fb7fa7000000ba7ba70002dcfb72dc000000000fa00000000003ee0003f00002f00002ec8668660002ec0002ec0003f08668660000000002e40000002dc2dc0002eca7a2ec0002ec2dc2dc000000a7aa7a)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff88008800 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffff88008800 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xffffffff88008800 target 6 [] from True.intro)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff88008800 target 8 :=
  certifiedStarts (mask := 0xaeecacec88000000) (flip := true) (pts := points 0x5113531300008800) (states := [[0x88008800, 0xffff00008800, 0xff00ff00000000, 0xf0f0f0f08000800, 0x3333333300000000, 0x5555555500000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff88008800h8

lemma f_ffffffff88008800_8 : LowU true 0xffffffff88008800 target 8 := Rowsffffffff88008800h8.result

end SixInput128114
