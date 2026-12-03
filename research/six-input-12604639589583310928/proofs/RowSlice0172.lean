import RowSlice0171

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff0000cccch9
def group9_2States : List Position := (readCodes 21 0xb65a65965865b64a64964864753653553453743643543443752652552452742).map (stepNumber 0xffffffff0000cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_2 : verifiedNodes 0xffffffff0000cccc target 6 group9_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1059], .cut 2 [35], .cut 4 [1059], .cut 2 [2083], .cut 4 [1059], .cut 11 [1061], .cut 11 [1061], .cut 12 [1060], .cut 11 [1061], .cut 5 [34], .cut 11 [1093], .cut 5 [2082], .cut 11 [2117], .cut 21 [3109], .cut 15 [3109], .cut 21 [3109], .cut 21 [3109], .cut 21 [5], .cut 13 [1025], .cut 13 [2049], .cut 21 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffffff0000cccc target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ (group9_2States ++ []))))) (codes := (readCodes 180 0x1c71c7000bb0bb00001c71c7000bb0bb00009269260001c71c70009269260001c71c7866e3a8260871c7087087e3a0878661c70c7bab000bab087000087087000087bab000bab087000087866000866866000866087000087c7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfba7000ba7c7a000c7ac7a000c7aba7000ba7ba7000ba7c7a000c7ac7a000c7aba7000ba7ba7087087c7a28f08fc7a087087ba728f287a7a1c71c7000d369360001c71c7a7ad36d26000000000a7a000a7aa7a000a7a000000000000000000a7a000a7aa7a000a7a000000000000087087a7ac76faba7a087087000c76c66a7aba7ba7000fb7fa7000ba7ba7a7afb7bb70001c71c70009269260001c71c7000926926)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (verified_append group9_2 (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro)))))

def group0_2States : List Position := (readCodes 3 0xe50d50c50).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff0000cccc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [], .cut 13 []] (by decide +kernel)

def nodeState11 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555500004444], 6148914689804861440, 52428, 6148914689804878916, 3)

def group11_0States : List Position := (readCodes 25 0x752652552452a61661261961461751a51651251951551151451b41841b31831a21921950550).map (stepNumber 0xffffffff0000cccc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffffff0000cccc target 6 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [1029], .cut 13 [3077], .cut 1 [3076], .cut 2 [3077], .cut 7 [], .cut 1 [3076], .cut 8 [3077], .cut 1 [3076], .cut 1 [3076], .cut 5 [1028], .cut 5 [1028], .cut 1 [3076], .cut 7 [], .cut 1 [3076], .cut 7 [], .cut 5 [3076], .cut 1 [3076], .cut 1 [3076], .cut 7 [], .cut 1 [3076], .cut 16 [], .cut 2 [3], .cut 4 [3075], .cut 2 [2051], .cut 4 [3075]] (by decide +kernel)

def group11_1States : List Position := (readCodes 1 0x453).map (stepNumber 0xffffffff0000cccc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_1 : verifiedNodes 0xffffffff0000cccc target 6 group11_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2]] (by decide +kernel)

def nodeState12 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5555555500004444, 0x5f5f5f5f00000c0c], 6872316418017201164, 1085102592318508044, 6148914689804861440, 1)

def group12_0States : List Position := (readCodes 6 0x364064362062361061).map (stepNumber 0xffffffff0000cccc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffffffff0000cccc target 5 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 1 [], .cut 4 [], .cut 22 [], .cut 1 [1], .cut 17 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffffff0000cccc target 6 nodeState12 :=
  joinSelected (ps := (group12_0States ++ [])) (codes := (readCodes 29 0x1c7926e3a1c70008238230008241c78231c7087e3a1c7bab1c7000ba7ba7000000a7aa7a0001e80a3b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group11_2States : List Position := (readCodes 12 0xb65765764564754654554454763563753653).map (stepNumber 0xffffffff0000cccc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_2 : verifiedNodes 0xffffffff0000cccc target 6 group11_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2050], .cut 10 [], .cut 1 [3076], .cut 10 [], .cut 5 [1], .cut 15 [], .cut 5 [2049], .cut 21 [3077], .cut 15 [3077], .cut 21 [3077], .cut 13 [3077], .cut 5 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffffff0000cccc target 7 nodeState11 :=
  joinSelected (ps := (group11_0States ++ (group11_1States ++ ([nodeState12] ++ (group11_2States ++ []))))) (codes := (readCodes 174 0x9268640008648231c71c78230008238641c71c78640008648230008238230008238640008648660008660871c70870870000878661c70c7087000087bab000babbab000bab087000087087823087866927866866823823087927087c7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfc7a000c7aba7000ba7ba7000ba7c7a000c7aba7823823c7aa2b82bc7a823823ba7a2ba23ba7087087c7a28f08fc7a087087ba728f287a7a1c71c70000000000001c71c7a7a000a7aa7a000a7a000000000000000000a7a000a7a000823823a7ac33833a7a823823000c33c23000087087a7ac76faba7a087087000c76c66a7aba7ba7000fb7fa7000ba7ba7a7afb7bb7000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (verified_append group11_1 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group11_2 (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro)))))

def group0_3States : List Position := (readCodes 25 0xc32f51e51a51d51951c51f41b41e41d41c41841f31b31e31d31c31831f21e21a21d21921c21).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff0000cccc target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 18 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 8 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 19 [], .cut 1 [], .cut 1 [], .cut 4 []] (by decide +kernel)

def group0_4States : List Position := (readCodes 18 0xe53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffffff0000cccc target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 11 [], .cut 11 [], .cut 12 [], .cut 11 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState13 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5050505000004040, 0x5555555500004444], 5787213825698709568, 1085102592318508044, 6148914689804878916, 3)

def group13_0States : List Position := (readCodes 10 0x651251951551151451750650550450).map (stepNumber 0xffffffff0000cccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xffffffff0000cccc target 6 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [5], .cut 10 [], .cut 5 [2053], .cut 10 [], .cut 1 [3074], .cut 1 [], .cut 1 [], .cut 1 [3074], .cut 7 [], .cut 1 [3074]] (by decide +kernel)

def nodeState14 : Position := ([0xcccc, 0xafaf00008c8c, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5050505000004040, 0x5555555500004444], 193166154173580, 281470681795788, 5787213825698709568, 2)

def group14_0States : List Position := (readCodes 3 0x161151121).map (stepNumber 0xffffffff0000cccc nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xffffffff0000cccc target 5 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 23 [3074], .cut 1 [], .cut 5 [3074, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffffffff0000cccc target 6 nodeState14 :=
  joinSelected (ps := (group14_0States ++ [])) (codes := (readCodes 54 0x936824823823863823927927823826e3a866bbb823866823927c3aba7ba7c7ac7aba7ba7c7a82382b823a2386686e866a66a3aa3a000a7a000823927823c23866876866c6687aba7000ba7b8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group13_1States : List Position := (readCodes 8 0x454953553752652552452751).map (stepNumber 0xffffffff0000cccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_1 : verifiedNodes 0xffffffff0000cccc target 6 group13_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 4 [], .cut 4 [3074], .cut 4 [], .cut 4 [3074], .cut 5 [1026], .cut 1 [3074], .cut 21 []] (by decide +kernel)

def nodeState15 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5555555500004444, 0x7373737300004040], 8319119874441887808, 3689348813882916864, 5787213825698709568, 1)

def group15_0States : List Position := (readCodes 6 0x65363362062361061).map (stepNumber 0xffffffff0000cccc nodeState15)

end Rowsffffffff0000cccch9

end SixInput128114
