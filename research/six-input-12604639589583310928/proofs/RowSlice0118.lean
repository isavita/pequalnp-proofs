import RowSlice0117

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf0fffff0c0ccccch9

def floors : List (Nat × Nat) := [(0xc0ccccc0c0c0c0c,6), (0xc0f00000c0c0,5), (0xf5f50000c4c4,7), (0xc0cc0c00c0cc0c0,7), (0xc00cc00,3), (0xc00cc000c00cc00,6), (0xa0afafa00000000,6), (0xff000000cc00,6), (0xc0c44440c0c4444,6), (0xf0fcfcf00000000,6), (0xa00aa000c00cc00,6), (0x555500004444,5), (0x700770004004400,6), (0x777700004444,6), (0xe0eeeee00000000,6), (0x50f0000040c0,5), (0xeeee0000cccc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c0ccccc0c0c0c0c_6,⟨f_c0f00000c0c0_5,⟨f_f5f50000c4c4_7,⟨f_c0cc0c00c0cc0c0_7,⟨f_c00cc00_3,⟨f_c00cc000c00cc00_6,⟨f_a0afafa00000000_6,⟨f_ff000000cc00_6,⟨f_c0c44440c0c4444_6,⟨f_f0fcfcf00000000_6,⟨f_a00aa000c00cc00_6,⟨f_555500004444_5,⟨f_700770004004400_6,⟨f_777700004444_6,⟨f_e0eeeee00000000_6,⟨f_50f0000040c0_5,⟨f_eeee0000cccc_7,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0xf0fffff0c0ccccc target 0x1035313040c8c8c (points 0xe0cacec08004040) = true := by decide +kernel
def nodeState0 : Position := ([0xc0ccccc, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x303333300000000, 0x505555504044444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 3 0xe10d10c10).map (stepNumber 0xf0fffff0c0ccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xf0fffff0c0ccccc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState1 : Position := ([0xc0ccccc, 0xf0f000000000, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x303333300000000, 0x505555504044444], 264913582817280, 202165452, 264913582866624, 3)

def group1_0States : List Position := (readCodes 2 0x910510).map (stepNumber 0xf0fffff0c0ccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xf0fffff0c0ccccc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3140], .cut 1 []] (by decide +kernel)

def nodeState2 : Position := ([0xf0f000000000, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x30333330c0ccccc, 0x505555504044444], 217073501382429900, 202165452, 217073501180264448, 1)

def group2_0States : List Position := (readCodes 19 0xa52952b42842a32932b51851b41841b21721b40840b20720320b10710).map (stepNumber 0xf0fffff0c0ccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xf0fffff0c0ccccc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 2 [2116, 1093], .cut 3 [36], .cut 4 [], .cut 2 [1092, 1093], .cut 2 [3106, 1093], .cut 5 [], .cut 3 [3108], .cut 2 [1092, 1093], .cut 0 [], .cut 1 [1059], .cut 6 [], .cut 2 [1092, 1093], .cut 2 [1092, 1093], .cut 7 [1091, 1092], .cut 4 [], .cut 2 [1092, 1093], .cut 2 [1092, 1093], .cut 8 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xf0fffff0c0ccccc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 153 0xe41c71c70a3bb00a30a31c71c70e4bb00e34dc1c71c7ba73cf3c7ba71c71c74dc3cf1cfba70a30a34dc2ab4dc4dc0a34dcba72ab2a32dc1c71c700069c29c0001c71c72dc69c2dc0000a30a32dc4b32dc2dc0a32dc0004b34a32dcba70dc0004dc0dc000ba7ba72dc4dc2dc0001c70c708769c0870871c708700069c69c0009271e40870a30870879270870000a30a328fba72870874dc087087ba708728f4dc08f0000004871e69261e69071c71c79079269071e61c71c70009279279070a39079079279070000a3b8fb0fba790f9074dc907907ba7907b0f4dcb070000000000000000e6)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xf0fffff0c0ccccc target 5 [] from True.intro))

def group1_1States : List Position := (readCodes 25 0xb62862a52952b32732b61a61961861b51a51951851b41a41941841b31731331b21721950550).map (stepNumber 0xf0fffff0c0ccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xf0fffff0c0ccccc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 5 [3107], .cut 0 [], .cut 2 [2116], .cut 3 [36], .cut 4 [], .cut 2 [1092], .cut 7 [], .cut 7 [1091], .cut 7 [1091], .cut 7 [], .cut 2 [3106], .cut 5 [3107], .cut 5 [3107], .cut 2 [34], .cut 10 [], .cut 2 [2052], .cut 2 [1028], .cut 10 [], .cut 3 [3108], .cut 2 [1092], .cut 5 [3107], .cut 5 [3107], .cut 6 [], .cut 2 [1092]] (by decide +kernel)

def group1_2States : List Position := (readCodes 4 0xa63963a43943).map (stepNumber 0xf0fffff0c0ccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xf0fffff0c0ccccc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1092], .cut 7 [1091], .cut 2 [1092], .cut 8 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xf0fffff0c0ccccc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ (group1_2States ++ []))))) (codes := (readCodes 195 0x8649268248231c71c78239268238641c71c74dc1c71c7ba73cf3c7ba71c71c74dc3cf1cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc2dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc2dcba70dc0004dc0dc000ba7ba72dc4dc2dc0001c70c708769c0870871c708700069c69c08792708700082382300092792708782308728fba72870874dc087087ba708728f4dc08f0000004870009269260001c71c70009269260001c71c7000927927000823823000927927000823823000ba7ba70004dc4dc000ba7ba70004dc4dc0000000000000008660e41c71c70a39260a30a31c71c70e49260e30000000002ab4dc4dc0a3ba70a30a34dc4dc2abba72a34b32dc2dc0a3a7a0a30a32dc2dc4b3a7a4a3000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append group1_2 (show verifiedNodes 0xf0fffff0c0ccccc target 6 [] from True.intro)))))

def group0_1States : List Position := (readCodes 8 0xf30e30d30c30f20e20d20c20).map (stepNumber 0xf0fffff0c0ccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xf0fffff0c0ccccc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def nodeState3 : Position := ([0xc0ccccc, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x30333330c0ccccc, 0x505555504044444], 217073501382429900, 202165452, 217073501180264448, 1)

def group3_0States : List Position := (readCodes 25 0xd32932c32f51e51d51c51f41e41d41c41f31e31d31c31f21b21721f50e50d50c50f40b40740).map (stepNumber 0xf0fffff0c0ccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xf0fffff0c0ccccc target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [1060], .cut 2 [1060], .cut 9 [], .cut 11 [1027], .cut 12 [1060], .cut 10 [1060], .cut 3 [], .cut 2 [1060], .cut 2 [1060], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 0 [], .cut 1 [1059], .cut 9 [], .cut 1 [1059], .cut 6 [], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060]] (by decide +kernel)

def group3_1States : List Position := (readCodes 3 0xf32e32a32).map (stepNumber 0xf0fffff0c0ccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xf0fffff0c0ccccc target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [1059], .cut 2 [1060], .cut 2 [1060]] (by decide +kernel)

def nodeState4 : Position := ([0xc0ccccc, 0x33330000cccc, 0xf0f00000c0c0, 0xf00ff000c00cc, 0x30333330c0ccccc, 0x505555504044444], 56294136401100, 281470681795788, 217073501382429900, 0)

def group4_0States : List Position := (readCodes 4 0xa21921b10810).map (stepNumber 0xf0fffff0c0ccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xf0fffff0c0ccccc target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 2 [1060], .cut 3 [], .cut 3 []] (by decide +kernel)

def nodeState5 : Position := ([0xc0ccccc, 0xf0f00000c0c0, 0xf33ff000ccccc, 0x30333330c0ccccc, 0x505555504044444], 4279294961175756, 56294136401100, 4223219868106956, 1)

def group5_0States : List Position := (readCodes 2 0xb20820).map (stepNumber 0xf0fffff0c0ccccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xf0fffff0c0ccccc target 4 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060, 1152], .cut 7 [1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xf0fffff0c0ccccc target 5 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 84 0x8641c71c7823bb08238231c71c7864bb08630dc1c71c7ba769c09cba71c71c70dc69c0dcba78238230dce2b0dc0dc8230dcba7e2be238661c70c708769c0870871c708786669c69cbab927923087823087087927087bab823823babba76870870dc087087ba7087bab0dc0dc0000dc0dc907ba79079070dc907000ba785c)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xf0fffff0c0ccccc target 4 [] from True.intro))

def nodeState6 : Position := ([0xc0ccccc, 0x33330000cccc, 0xf0f00000c0c0, 0xf33ff000ccccc, 0x30333330c0ccccc, 0x505555504044444], 4279294961175756, 56294136401100, 4223219868106956, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xf0fffff0c0ccccc target 5 nodeState6 :=
  joinSelected (ps := []) (codes := (readCodes 34 0x1c7c231c7c631c749c1c74dcc234dc4dce230c708708769cbab087087c23ba70870874dc1c769c1c769c8230dc4dc907907c5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xf0fffff0c0ccccc target 4 [] from True.intro)

def group4_1States : List Position := (readCodes 7 0xa51951b41741731a31931).map (stepNumber 0xf0fffff0c0ccccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xf0fffff0c0ccccc target 5 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 2 [1060], .cut 2 [1060], .cut 13 [1060], .cut 11 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xf0fffff0c0ccccc target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ ([nodeState6] ++ (group4_1States ++ []))))) (codes := (readCodes 87 0xc641c71c7c23bb0c23c231c71c7c64bb0c634dc1c71c7ba73cf3c7ba71c71c74dc3cf1cfba7c23c234dce2b4dc4dcc234dcba7e2be232dc1c71c700069c29c0001c71c72dc69c2dc0000008232dc0000dc0004dc0dc0000000002dc4dc2dc2dc087087000bab4870000870872dcbab2dc0002dc2dc907a7a9079072dc907000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 5 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_1 (show verifiedNodes 0xf0fffff0c0ccccc target 5 [] from True.intro)))))

end Rowsf0fffff0c0ccccch9

end SixInput128114
