import RowSlice0027

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f044444040h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0x4444404044444040,5), (0xff000000440000,4), (0x7700700044004000,5), (0xc0cc0c004044040,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_4444404044444040_5,⟨f_ff000000440000_4,⟨f_7700700044004000_5,⟨f_c0cc0c004044040_5,True.intro⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xfffff0f044444040 target 0xaeeca0e000404040 (points 0x5113501044040000) = true := by decide +kernel
def nodeState0 : Position := ([0x44444040, 0xf0f000004040, 0xff00f000440040, 0xf0f000004040000, 0x3333303000000000, 0x5555505044444040], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 21 0xc21f50b50750d40940540f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xfffff0f044444040 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xfffff0f044444040 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0x44444040, 0xff00f000440040, 0xfff0f000444040, 0xf0f000004040000, 0x3333303000000000, 0x5555505044444040], 72041032648507456, 264913582833728, 71777149857824832, 1)

def group1_0States : List Position := (readCodes 16 0xb52852a42942a32932b51851a41941a31931b21721620420).map (stepNumber 0xfffff0f044444040 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xfffff0f044444040 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 2 [], .cut 3 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xfffff0f044444040 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 123 0xc74926926927bb0927927926926c74bb0baec66e3ac26487926487487e3a487c66926926487c33487c66927c66c66c33c6648792748700092692678fe3a78f78f92678f000e3af2e78f92778f000e3be3b00092792778fe3b78f78f487487000fbbfbb00048748778ffbb68f000926926ba7b2eba7ba7926926000b2eb26ba7927927000e3be3b000927927ba7e3bb27ba7487487000fbb48f000487487ba7fbbba70000007876bb78f78fb8f000b8fb8f78f78f6bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xfffff0f044444040 target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 25 0xd42c42f32e32d32c32f51b51e51d51c51851f41e41a41d41941c41d31931531f21e21a21d21).map (stepNumber 0xfffff0f044444040 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xfffff0f044444040 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 18 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42).map (stepNumber 0xfffff0f044444040 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xfffff0f044444040 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xfffff0f044444040 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ []))))) (codes := (readCodes 204 0xc74926926000927bb0927000927926926000c74bb0bae000c76e3ac36000497926497000497e3a497000c76926926000497c33497000c76927927000c76c33c33000497927497000c7a926926000797b2e797000797926797000c7ab2eb26000797927797000c7ae3bc7a000c7a927927000797e3b797000797497497000c7afbbfb3000c7a497497000797fbb69700000092692600078fd3678f00078f92678f000000d36d2600078f92778f000000c33c3300000092792700078fc3378f00000000048700078fba7787000000797787000000ba7ba700078f79778f0000000004b4000000000907000b8f497b8f0004b3c764b30004b3497497000b8fc76b8f000b8f797b870004b3ba7b870004b3797797000b8fba7b8f0004b378f78f000b8f000b8f000b8f78f78f0004b30004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xfffff0f044444040 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (show verifiedNodes 0xfffff0f044444040 target 6 [] from True.intro)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfffff0f044444040 target 8 :=
  certifiedStarts (mask := 0xaeeca0e000404040) (flip := true) (pts := points 0x5113501044040000) (states := [[0x44444040, 0xf0f000004040, 0xff00f000440040, 0xf0f000004040000, 0x3333303000000000, 0x5555505044444040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsfffff0f044444040h8

lemma f_fffff0f044444040_8 : LowU true 0xfffff0f044444040 target 8 := Rowsfffff0f044444040h8.result

end SixInput128114
