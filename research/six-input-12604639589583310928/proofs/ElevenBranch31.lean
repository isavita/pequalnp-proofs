import ElevenBranch30

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group93_0 : verifiedNodes 0xffffffffffffffff target 7 group93_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 88 [1061], .cut 24 [], .cut 29 [1028], .cut 4 [], .cut 29 [1028], .cut 24 [], .cut 14 [], .cut 2 [], .cut 19 [1027], .cut 58 [], .cut 29 [1028], .cut 2 [], .cut 29 [1028], .cut 58 [], .cut 19 [1027], .cut 3 [], .cut 26 [], .cut 88 [1061], .cut 84 [1027], .cut 79 [], .cut 29 [1028], .cut 26 [], .cut 29 [1028], .cut 87 [1061], .cut 79 [], .cut 88 [1061], .cut 84 [1027], .cut 22 [], .cut 29 [1028], .cut 88 [1061], .cut 12 []] (by decide +kernel)

def group93_1States : List Position := (readCodes 9 0xf54e54654d54c54454f63b63763).map (stepNumber 0xffffffffffffffff nodeState93)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group93_1 : verifiedNodes 0xffffffffffffffff target 7 group93_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 88 [1061], .cut 12 [], .cut 12 [], .cut 12 [], .cut 29 [1028], .cut 12 [], .cut 29 [1028], .cut 22 []] (by decide +kernel)

def nodeState94 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x131313135f5f5f5f, 0x5555555555555555], 1374463285203525471, 3689348818177884159, 6872316419617283935, 0)

def group94_0States : List Position := (readCodes 22 0xf54e54d54c54f43e43d43c43f42e42d42c42f41e41d41c41f40740e40d40540c40).map (stepNumber 0xffffffffffffffff nodeState94)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group94_0 : verifiedNodes 0xffffffffffffffff target 6 group94_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 88 [1061], .cut 24 [], .cut 14 [], .cut 29 [1028], .cut 43 [], .cut 43 [], .cut 40 [1027], .cut 19 [1027], .cut 40 [1027], .cut 19 [1027], .cut 84 [1027], .cut 21 [], .cut 84 [1027], .cut 21 [], .cut 22 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 29 [1028], .cut 29 [1028], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound94 : excluded 0xffffffffffffffff target 7 nodeState94 :=
  joinSelected (ps := (group94_0States ++ [])) (codes := (readCodes 80 0x86461a145000823bae14500082361a61a000864bae863000bab823456000005927005000005823005000bab927923000ba7823823000715a2b715000715823715000ba7a2ba2300015682315600070dc3370d00070d82370d000156c33156000166000b8d000905823905000905000905000166823823)) (by decide) (by decide) (by decide +kernel) (verified_append group94_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group93_2States : List Position := (readCodes 14 0xf65b65765f64b64764364e64664d64564c64864464).map (stepNumber 0xffffffffffffffff nodeState93)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group93_2 : verifiedNodes 0xffffffffffffffff target 7 group93_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 88 [1061], .cut 12 [], .cut 22 [], .cut 29 [1028], .cut 12 [], .cut 29 [1028], .cut 47 [], .cut 22 [], .cut 12 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 29 [1028]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound93 : excluded 0xffffffffffffffff target 8 nodeState93 :=
  joinSelected (ps := (group93_0States ++ (group93_1States ++ ([nodeState94] ++ (group93_2States ++ []))))) (codes := (readCodes 96 0x14500000000000000082300082300082300082300000000000000086461a61a00082300082300082361a61a00086400086300000000045600000061a61a00000500000500000000000000071500071500071500071500000000000000015600015600070d00070d00070d00070d000156000156000166000166000905000905000905000905000166000166)) (by decide) (by decide) (by decide +kernel) (verified_append group93_0 (verified_append group93_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState94] from ⟨nodeBound94, True.intro⟩) (verified_append group93_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group71_8States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_8 : verifiedNodes 0xffffffffffffffff target 8 group71_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 []] (by decide +kernel)

def nodeState95 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group95_0States : List Position := (readCodes 5 0x650d50550c50450).map (stepNumber 0xffffffffffffffff nodeState95)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group95_0 : verifiedNodes 0xffffffffffffffff target 7 group95_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 31 [], .cut 24 [], .cut 14 [], .cut 4 []] (by decide +kernel)

def nodeState96 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5050505050505050, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def nodeState97 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333350505050, 0x5050505050505050, 0x5555555555555555], 3689348815230357584, 2947526575, 3689348818177884159, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound97 : excluded 0xffffffffffffffff target 6 nodeState97 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x92682461a82361a82392792782341661a456bab45686682345641a71571545a45a71571545a45a71571545a71545a45671515670d70d15615670d70d15615670d70d15670d05625a70d70570515670d61a905905063023905905023b8d905905023905023456905b0590590590dd05905905915)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group96_0States : List Position := (readCodes 2 0x361160).map (stepNumber 0xffffffffffffffff nodeState96)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group96_0 : verifiedNodes 0xffffffffffffffff target 6 group96_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound96 : excluded 0xffffffffffffffff target 7 nodeState96 :=
  joinSelected (ps := ([nodeState97] ++ (group96_0States ++ []))) (codes := (readCodes 77 0x92661a82361a86382392792782341661a456bab82345645692741a71571545a45a71571545a823715715a2371545a45671515670d70d15615670d70d15682370d70dc2370d05625a70d70570515670d61a905905e3a00061ae3a61ae3a00000045686645686645a71545a71515670d15670d166)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState97] from ⟨nodeBound97, True.intro⟩) (verified_append group96_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
