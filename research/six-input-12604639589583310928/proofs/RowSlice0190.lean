import RowSlice0189

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows55f555f544c444c4h8

def floors : List (Nat × Nat) := [(0x44c4000044c4,5), (0x4444444444444444,5), (0x5555000044440000,4), (0x5500440044004400,5), (0x50f0000040c0,5), (0x44c4000044c40000,3), (0x31003100c400c4,5), (0x40c040c0,3), (0x8044c4008044c4,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_44c4000044c4_5,⟨f_4444444444444444_5,⟨f_5555000044440000_4,⟨f_5500440044004400_5,⟨f_50f0000040c0_5,⟨f_44c4000044c40000_3,⟨f_31003100c400c4_5,⟨f_40c040c0_3,⟨f_8044c4008044c4_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0x55f555f544c444c4 target 0x5111511144040484 (points 0x4e404e400c04040) = true := by decide +kernel
def nodeState0 : Position := ([0x44c444c4, 0x55f5000044c4, 0xa000a000800080, 0xf500f500c400c4, 0x505050504040404, 0x1131113100000000], 0, 0, 0, 0)

def nodeState1 : Position := ([0x44c4, 0x44c444c4, 0xa000a000800080, 0xf500f500c400c4, 0x505050504040404, 0x1131113100000000], 17604, 1153713348, 94510755366084, 0)

def group1_0States : List Position := (readCodes 6 0xa40940730530b10710).map (stepNumber 0x55f555f544c444c4 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0x55f555f544c444c4 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [2115], .cut 2 [], .cut 3 [67], .cut 4 [], .cut 4 []] (by decide +kernel)

def nodeState2 : Position := ([0x44c444c4, 0xa000a000800080, 0xf500f500c400c4, 0x505050504040404, 0x11311131000044c4], 1238790274654684356, 17604, 1238790274654666752, 1)

def group2_0States : List Position := (readCodes 10 0xa42942a32932b41841931531b21721).map (stepNumber 0x55f555f544c444c4 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0x55f555f544c444c4 target 4 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [67], .cut 3 [67, 1056], .cut 1 [67], .cut 4 [1059], .cut 1 [67], .cut 5 [], .cut 4 [1059], .cut 3 [67, 1056], .cut 6 [2145], .cut 3 [67, 1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0x55f555f544c444c4 target 5 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 102 0x49782309708778f08708782308749778f4877971d878700078f7870001d81d879778f78f79708708700028f08f00008708779728f2870001d81d71c778f1c71c71d81c700078f78f0000004980000001cf4a378f78f90782390790778f9074a38239179070870874a3bab4a34a3087087907bab807b0f797b07907ba7907907797907b0fba790f9071c71c71e69261e61e61c71c7907926907)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0x55f555f544c444c4 target 4 [] from True.intro))

def group1_1States : List Position := (readCodes 20 0xa54954a53953a43943752552942542b32732951551b41841a21921950550).map (stepNumber 0x55f555f544c444c4 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0x55f555f544c444c4 target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 1 [67], .cut 1 [67], .cut 1 [67], .cut 4 [], .cut 4 [], .cut 7 [], .cut 1 [67], .cut 1 [67], .cut 3 [67], .cut 1 [67], .cut 4 [], .cut 1 [67], .cut 1 [67], .cut 4 [], .cut 3 [67], .cut 1 [67], .cut 1 [67], .cut 1 [67], .cut 1 [67]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0x55f555f544c444c4 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ [])))) (codes := (readCodes 135 0x87823087000927827000823823087927087797823797000a2b82b000823823797a2b79779708708700028f08f00008708779728f2871c70001c79268238239260009261c78231c70000004980000001cf0000009170000870874a3bab4a34a3087087000bab7ab6ab7977974a3ba7b974a37977976abba76a34a31c71c70009269260001c71c74a39264a300000000078f08708700049709700008708778f49748778f0007871d87977871d80001d878f79778f78f1c71c71d89261d71d81c71c778f92678f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0x55f555f544c444c4 target 5 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (show verifiedNodes 0x55f555f544c444c4 target 5 [] from True.intro))))

def group0_0States : List Position := (readCodes 25 0xc31f21e21d21c21d50950550f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10).map (stepNumber 0x55f555f544c444c4 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0x55f555f544c444c4 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 []] (by decide +kernel)

def group0_1States : List Position := (readCodes 25 0xe52d52552c52d42942542f32b32732f51e51a51d51951c51f41e41a41d41941c41f31e31d31).map (stepNumber 0x55f555f544c444c4 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0x55f555f544c444c4 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 4 [], .cut 0 [], .cut 8 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 20 0xf54e54a54d54954c54f53e53a53d53953c53f43e43a43d43943c43f52752).map (stepNumber 0x55f555f544c444c4 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0x55f555f544c444c4 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0x55f555f544c444c4 target 7 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ (group0_1States ++ (group0_2States ++ []))))) (codes := (readCodes 204 0x87823087000000927827000000823823000087927087000797823797000000a2b82b000000823823000797a2b79700079708708700000028f08f00000008708700079728f2870001c70001c70009268238230009260009260001c78231c70000000004980000000001cf00078f82378f000000c3383300000082382300078fc3378f00078f08708700000049709700000008708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f00078f1c71c70001d8d361d70001d81c71c700078fd3678f000000000907000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f000b8f1c71c70001e89269260001e81c71c7000b8f926b8f0004b378f78f000b8f000b8f000b8f78f78f0004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0x55f555f544c444c4 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append group0_1 (verified_append group0_2 (show verifiedNodes 0x55f555f544c444c4 target 6 [] from True.intro)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x55f555f544c444c4 target 8 :=
  certifiedStarts (mask := 0x5111511144040484) (flip := false) (pts := points 0x4e404e400c04040) (states := [[0x44c444c4, 0x55f5000044c4, 0xa000a000800080, 0xf500f500c400c4, 0x505050504040404, 0x1131113100000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rows55f555f544c444c4h8

lemma f_55f555f544c444c4_8 : LowU true 0x55f555f544c444c4 target 8 := Rows55f555f544c444c4h8.result

end SixInput128114
