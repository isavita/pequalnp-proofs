import RowSlice0166

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffcccc0000cccch8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffcccc0000cccc target 5 nodeState8 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x1c7bb01c7e3ac241c7c231c7c23d27d27c23c360870870c7c76087087bab087d27c230871c73c71c71cfc7aba7ba7c7ac23c2bc23e2308708f0872871c7b8f1c71e70a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro)

def group7_1States : List Position := (readCodes 1 0x640).map (stepNumber 0xffffcccc0000cccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_1 : verifiedNodes 0xffffcccc0000cccc target 5 group7_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 []] (by decide +kernel)

def nodeState9 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5050404000000000, 0x5555444400004444], 5787196164793171968, 52428, 5787196164793188416, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffcccc0000cccc target 5 nodeState9 :=
  joinSelected (ps := []) (codes := (readCodes 39 0xbb0c241c7c231c7c23d27d27c23c360870870c7bab087d27c230871c73c71c71cfc7aba7ba7c7ac23c2bc23e2308708f0872871c70a31c70e3b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro)

def group7_2States : List Position := (readCodes 14 0xb54754653453743643543443942542741641541441).map (stepNumber 0xffffcccc0000cccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_2 : verifiedNodes 0xffffcccc0000cccc target 5 group7_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 11 [3139], .cut 0 [], .cut 11 [1091], .cut 18 [], .cut 10 [], .cut 7 [], .cut 10 [], .cut 7 [], .cut 10 [], .cut 7 [3073], .cut 7 [3073], .cut 4 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffcccc0000cccc target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ ([nodeState8] ++ (group7_1States ++ ([nodeState9] ++ (group7_2States ++ [])))))) (codes := (readCodes 54 0x1c7c64e3ac24c23000c23c23e3ac23c64000c63c23000c23d27000d27d27000d27c23000c23000000087c7a000c7aba7000ba7ba7000ba7c7a000c7a0a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group7_1 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group7_2 (show verifiedNodes 0xffffcccc0000cccc target 5 [] from True.intro))))))

def group0_3States : List Position := (readCodes 4 0xf43e43d43c43).map (stepNumber 0xffffcccc0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffcccc0000cccc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 10 [], .cut 7 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffcccc0000cccc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ (group0_2States ++ ([nodeState7] ++ (group0_3States ++ [])))))))) (codes := (readCodes 148 0xc64d36c24000c231c71c7000c23d36c23000c641c71c7000c76e3ac360000871c7087000087e3a087000c761c70c7000087c23087000c76d27c27000c76c23c23000087d27087000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7c23c23000c7ae2bc2b000c7ac23c23000ba7e2be23000ba7087087000c7a28f08f000c7a087087000ba728f2870000e41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e3000000000d07000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f000b870000a3ba7b870000a30000a3000b8fba7b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group0_3 (show verifiedNodes 0xffffcccc0000cccc target 6 [] from True.intro))))))))

def nodeState10 : Position := ([0xcccc, 0xcccc0000cccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5555444400004444], 0, 0, 0, 0)

def group10_0States : List Position := (readCodes 25 0xd21921c21821f50e50d50c50d40940540140f30e30d30c30f20720e20d20520c20f10b10710).map (stepNumber 0xffffcccc0000cccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffcccc0000cccc target 6 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 7 [], .cut 7 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 5 [], .cut 5 [], .cut 4 [], .cut 5 [], .cut 9 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 10 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 0 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def group10_1States : List Position := (readCodes 25 0xd32c32f51b51e51a51d51951c51851d41941541f31b31e31a31d31931c31831f21b21e21a21).map (stepNumber 0xffffcccc0000cccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_1 : verifiedNodes 0xffffcccc0000cccc target 6 group10_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 4 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 4 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 15 [], .cut 15 []] (by decide +kernel)

def group10_2States : List Position := (readCodes 22 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffcccc0000cccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_2 : verifiedNodes 0xffffcccc0000cccc target 6 group10_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 15 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 17 [], .cut 16 [], .cut 16 [], .cut 16 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffcccc0000cccc target 7 nodeState10 :=
  joinSelected (ps := (group10_0States ++ (group10_1States ++ (group10_2States ++ [])))) (codes := (readCodes 204 0xc74d36c34000c331c71c7000c33d36c33000c741c71c7000c76e3ac360000871c7087000087e3a087000c761c70c7000087c33087000c76d37c76000c76c33c33000087d37087000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7c33ba7000c7ae3bc7a000c7ac33c33000ba7e3bba7000ba7087087000c7a28f08f000c7a087087000ba728f2870000001c71c7000000d36d360000001c71c7000000d36fb0000000000c23000000087087000000c76fab000000087087000000c76c76000000ba7ba7000000fb7fa7000000ba7ba7000000fb7bb70000e41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e3000000000000000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f000b870000a3ba7b870000a30000a3000b8fba7b8f000000000f8f)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (verified_append group10_1 (verified_append group10_2 (show verifiedNodes 0xffffcccc0000cccc target 6 [] from True.intro))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffcccc0000cccc target 8 :=
  certifiedStarts (mask := 0xaeec8ccc00004040) (flip := true) (pts := points 0x5113400000008c8c) (states := [[0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5555444400004444], [0xcccc, 0xcccc0000cccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5555444400004444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, ⟨nodeBound10, True.intro⟩⟩

end Rowsffffcccc0000cccch8

lemma f_ffffcccc0000cccc_8 : LowU true 0xffffcccc0000cccc target 8 := Rowsffffcccc0000cccch8.result

end SixInput128114
