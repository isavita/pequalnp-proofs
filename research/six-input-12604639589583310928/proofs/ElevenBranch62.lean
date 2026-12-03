import ElevenBranch61

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group179_0States : List Position := (readCodes 1 0xc50).map (stepNumber 0xffffffffffffffff nodeState179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group179_0 : verifiedNodes 0xffffffffffffffff target 7 group179_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

def nodeState180 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x50505050ffffffff, 0x5500550055005500], 5787213829993660415, 4294967295, 5787213827046133840, 1)

def group180_0States : List Position := (readCodes 1 0x175).map (stepNumber 0xffffffffffffffff nodeState180)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group180_0 : verifiedNodes 0xffffffffffffffff target 6 group180_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound180 : excluded 0xffffffffffffffff target 7 nodeState180 :=
  joinSelected (ps := (group180_0States ++ [])) (codes := (readCodes 82 0x61ae3a61ae3a14534d00014592661a61c61a69a8239279278231451c514514741661e61a416826416416826005418416416496715c3a41a41ac3a14534514541a41c41a41a49a41641a416a6615670d70d156a7a70d70da7a14570d14515578d70d70d70f70d01625a70d70d15615670d905b0db0d9050a3145905)) (by decide) (by decide) (by decide +kernel) (verified_append group180_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def nodeState181 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5500550055005500], 2947526575, 4294967295, 5787213827046133840, 2)

def group181_0States : List Position := (readCodes 4 0x176361350150).map (stepNumber 0xffffffffffffffff nodeState181)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group181_0 : verifiedNodes 0xffffffffffffffff target 6 group181_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [3073], .cut 105 [], .cut 31 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound181 : excluded 0xffffffffffffffff target 7 nodeState181 :=
  joinSelected (ps := (group181_0States ++ [])) (codes := (readCodes 81 0x92661a00061a61a61c61a69a82392792682341661e61a416bab41841641649671541a92e92641a41c41a41a49a41641a416a6615670d70d15615670d70d15678d70d70d70f70d01625a70d70d15615670d905b0db0d90500061ae3a61ae3a14500082300082341682641682641ac3a41ac3a15670d15670d0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group181_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group179_1States : List Position := (readCodes 32 0x765e65a65d65965565165c65f64e64d64c64f54e54d54c54d53953553f52e52a52652d52952c52452f51e51d51c51f50).map (stepNumber 0xffffffffffffffff nodeState179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group179_1 : verifiedNodes 0xffffffffffffffff target 7 group179_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 58 [3073], .cut 15 [], .cut 31 [], .cut 26 [], .cut 84 [], .cut 82 [], .cut 27 [3074], .cut 26 [], .cut 99 [3074], .cut 84 [], .cut 34 [2112], .cut 84 [], .cut 84 [], .cut 84 [], .cut 31 [], .cut 79 [3073], .cut 31 [], .cut 79 [3073], .cut 34 [2112], .cut 79 [3073], .cut 79 [3073], .cut 34 [2112], .cut 34 [2112], .cut 3 [], .cut 12 [], .cut 84 [], .cut 84 [], .cut 26 [], .cut 84 [], .cut 20 []] (by decide +kernel)

def group179_2States : List Position := (readCodes 1 0xf65).map (stepNumber 0xffffffffffffffff nodeState179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group179_2 : verifiedNodes 0xffffffffffffffff target 7 group179_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound179 : excluded 0xffffffffffffffff target 8 nodeState179 :=
  joinSelected (ps := (group179_0States ++ ([nodeState180] ++ ([nodeState181] ++ (group179_1States ++ (group179_2States ++ [])))))) (codes := (readCodes 100 0x14500014500000061a34d00000000000000014561a14500082361a61a000a2b69c61c000a2b61a61a00082369c69a0008231451450009271c71c50009271451450008231c714700000000000500041a14514500000000034500000014514500041a00041a00015614514500070dd3670d00070d145145000156d361550000a31451450009059269050009051451450000a3926d16)) (by decide) (by decide) (by decide +kernel) (verified_append group179_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState180] from ⟨nodeBound180, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState181] from ⟨nodeBound181, True.intro⟩) (verified_append group179_1 (verified_append group179_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def nodeState182 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5500550055005500, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group182_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffffffffff nodeState182)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group182_0 : verifiedNodes 0xffffffffffffffff target 7 group182_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 65 []] (by decide +kernel)

def nodeState183 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def group183_0States : List Position := (readCodes 8 0x371370360260160060350150).map (stepNumber 0xffffffffffffffff nodeState183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group183_0 : verifiedNodes 0xffffffffffffffff target 6 group183_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [], .cut 43 [], .cut 34 [], .cut 84 [], .cut 84 [], .cut 34 [], .cut 82 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound183 : excluded 0xffffffffffffffff target 7 nodeState183 :=
  joinSelected (ps := (group183_0States ++ [])) (codes := (readCodes 86 0x61a824823823863823a2ba2b823416416bab456456babbab4564584564564d641a92645a71545c45a45a4da45645a456a6615670d70d15615670d70d15678d70d70d70f70d05625a70d70d15615670d000905905926905b0db0d90500092614514500000000000000082300082300500545686645ac7a45ac7a15670d15670d0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group183_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group182_1States : List Position := (readCodes 32 0x565165865465065774674574474764664564464754654554454953553752a52652252952552152452751651551451750).map (stepNumber 0xffffffffffffffff nodeState182)


end SixInput128114.RootEleven
