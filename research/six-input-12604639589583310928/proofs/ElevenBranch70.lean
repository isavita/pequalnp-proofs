import ElevenBranch69

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group206_1States : List Position := (readCodes 13 0x772572762662562462752652552452771571761).map (stepNumber 0xffffffffffffffff nodeState206)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group206_1 : verifiedNodes 0xffffffffffffffff target 7 group206_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 25 [1088, 1030], .cut 31 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 82 [], .cut 31 [], .cut 54 [], .cut 65 [], .cut 31 [], .cut 54 [], .cut 31 []] (by decide +kernel)

def nodeState208 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 6872316418269843215, 1085102592571150095, 5787213825698693120, 1)

def group208_0States : List Position := (readCodes 15 0xb65765565865b64764364564864b54754b63863743543).map (stepNumber 0xffffffffffffffff nodeState208)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group208_0 : verifiedNodes 0xffffffffffffffff target 6 group208_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 18 [], .cut 29 [], .cut 34 [], .cut 29 [], .cut 18 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound208 : excluded 0xffffffffffffffff target 7 nodeState208 :=
  joinSelected (ps := (group208_0States ++ [])) (codes := (readCodes 99 0x41661a45641661a00061a000456456000000000bab456456bab0000050004560050000001450004564568234d84588234564560004d84d686461a61a82369c61c82361a61a86469c69a823000823927bab923927000827823bab82371545671545aa6e45a45a456456715a6e71570d86670d25a45605625a86625a70d45670d1664564560a38660a30a3456905166866905)) (by decide) (by decide) (by decide +kernel) (verified_append group208_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group206_2States : List Position := (readCodes 24 0xb76776b75775375b65765365764664564464754654554454a73673973473963563953553).map (stepNumber 0xffffffffffffffff nodeState206)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group206_2 : verifiedNodes 0xffffffffffffffff target 7 group206_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 16 [], .cut 31 [], .cut 31 [], .cut 39 [5], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound206 : excluded 0xffffffffffffffff target 8 nodeState206 :=
  joinSelected (ps := (group206_0States ++ ([nodeState207] ++ (group206_1States ++ ([nodeState208] ++ (group206_2States ++ [])))))) (codes := (readCodes 219 0x14500000000000000000086461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082382300082392700092792700092782300082300000041600061a61a4560004560000000050000000004d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00045a71500071571500071545a00045a715000715ba7000ba7ba7000ba7715000715797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71515600015670d61a70d70d00070d15661a15615600015670d00070d70d00070d15600015670d00070d00000000000000000070d00070d78f82378d70dc3370d70d82370d78fc3370f70d86670d25a45605625a86625a70d45670d70dba7705156715705156ba715670d71570d0e461a61a0a3e3a0a30a361a61a0e4e3ae1a000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group206_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState207] from ⟨nodeBound207, True.intro⟩) (verified_append group206_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState208] from ⟨nodeBound208, True.intro⟩) (verified_append group206_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group187_3States : List Position := (readCodes 1 0x451).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_3 : verifiedNodes 0xffffffffffffffff target 8 group187_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 []] (by decide +kernel)

def nodeState209 : Position := ([0xffffffff, 0x505000005050, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 88304527626320, 281470681808895, 5787213827046133840, 0)

def group209_0States : List Position := (readCodes 2 0x510410).map (stepNumber 0xffffffffffffffff nodeState209)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group209_0 : verifiedNodes 0xffffffffffffffff target 7 group209_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 14 []] (by decide +kernel)

def nodeState210 : Position := ([0xffffafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 4294946735, 4294967295, 88304527626320, 2)

def group210_0States : List Position := (readCodes 11 0x172262162361061360260160060350150).map (stepNumber 0xffffffffffffffff nodeState210)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group210_0 : verifiedNodes 0xffffffffffffffff target 6 group210_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 43 [], .cut 19 [], .cut 18 [], .cut 28 [], .cut 19 [], .cut 28 [], .cut 31 [], .cut 94 [], .cut 80 [], .cut 25 [1088, 2053, 2055]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound210 : excluded 0xffffffffffffffff target 7 nodeState210 :=
  joinSelected (ps := (group210_0States ++ [])) (codes := (readCodes 102 0x71e61a61c61a69a82392792782341661a4564154584564564d641a71571545a45a71571545a79571571571771545a45671515621a0001561560000001561581561561d605605625a15605a71515671561a905905e3a000905905000b8d905905907905866456905b0590590590dd05905905a7a61ae3a61ae3a000000000000000823000823456866456866715ba7715ba7156a7a70d70dd15)) (by decide) (by decide) (by decide +kernel) (verified_append group210_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group209_1States : List Position := (readCodes 32 0x772a72972572172762a62662262962562162b71771371b61761361b51a51951851941541141b31a31931831b21721710).map (stepNumber 0xffffffffffffffff nodeState209)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group209_1 : verifiedNodes 0xffffffffffffffff target 7 group209_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 69 [], .cut 84 [], .cut 82 [], .cut 82 [], .cut 84 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 81 [2112], .cut 19 [], .cut 31 [], .cut 2 [], .cut 41 [], .cut 31 [], .cut 19 [], .cut 25 [1088, 2053], .cut 13 [], .cut 31 [], .cut 31 [], .cut 13 []] (by decide +kernel)


end SixInput128114.RootEleven
