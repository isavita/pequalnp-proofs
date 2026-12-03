import ElevenBranch38

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group99_6States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_6 : verifiedNodes 0xffffffffffffffff target 8 group99_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 110 [3109]] (by decide +kernel)

def nodeState116 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group116_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffffffffff nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_0 : verifiedNodes 0xffffffffffffffff target 7 group116_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 []] (by decide +kernel)

def nodeState117 : Position := ([0x50505050, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 1347440720, 4294967295, 5787213827046133840, 0)

def nodeState118 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 1085102593918590815, 1347440720, 1085102592571150095, 1)

def group118_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffffffffff nodeState118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group118_0 : verifiedNodes 0xffffffffffffffff target 5 group118_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound118 : excluded 0xffffffffffffffff target 6 nodeState118 :=
  joinSelected (ps := (group118_0States ++ [])) (codes := (readCodes 78 0x4582461a82361a82300592700541641661a45600500000545645686682345641a71571545a00520500500d71582b823715456715715a6615670d70d15600540500501570d83382370d05670d70d15670570515670d61a02361a06300573b005023166b8db8d45616471502371522370d02370d423)) (by decide) (by decide) (by decide +kernel) (verified_append group118_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def nodeState119 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333350505050, 0x5050505050505050, 0x5555555555555555], 3689348815230357584, 1347440720, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound119 : excluded 0xffffffffffffffff target 6 nodeState119 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x92682461a82361a82392792782341661a456bab45686682345641a71571545a45a71571545a45a71571545a71545a45671515670d70d15615670d70d15615670d70d15670d05625a70d70570515670d61a905905063023905905023b8d905905023905023456905b0590590590dd05905905915)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group117_0States : List Position := (readCodes 4 0x261161370360).map (stepNumber 0xffffffffffffffff nodeState117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group117_0 : verifiedNodes 0xffffffffffffffff target 6 group117_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3109], .cut 14 [], .cut 14 [], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound117 : excluded 0xffffffffffffffff target 7 nodeState117 :=
  joinSelected (ps := ([nodeState118] ++ ([nodeState119] ++ (group117_0States ++ [])))) (codes := (readCodes 73 0x92682461a82361a82392792782341661a456bab45686682345641a71571545a45a71571545a71582b82371571545a45671515670d70d15615670d70d15670d83382370d70d05625a70d70570515670d61a02361a06302300000000000000000071545a71545a70d15670d156b8d)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState118] from ⟨nodeBound118, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState119] from ⟨nodeBound119, True.intro⟩) (verified_append group117_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group116_1States : List Position := (readCodes 3 0x650d50550).map (stepNumber 0xffffffffffffffff nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_1 : verifiedNodes 0xffffffffffffffff target 7 group116_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 14 [], .cut 4 []] (by decide +kernel)

def nodeState120 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def group120_0States : List Position := (readCodes 3 0x361160150).map (stepNumber 0xffffffffffffffff nodeState120)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group120_0 : verifiedNodes 0xffffffffffffffff target 6 group120_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 24 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound120 : excluded 0xffffffffffffffff target 7 nodeState120 :=
  joinSelected (ps := (group120_0States ++ [])) (codes := (readCodes 77 0x92682461a82361a82392792782341661a456bab45686682345641a71571545a45a71571545a71582b82371571545a45671515670d70d15615670d70d15670d83382370d70d05625a70d70570515670d61ab8db8de3a00061ae3a61ae3a00000045686645686645a71545a71515670d15670d023)) (by decide) (by decide) (by decide +kernel) (verified_append group120_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group116_2States : List Position := (readCodes 3 0x451f50750).map (stepNumber 0xffffffffffffffff nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_2 : verifiedNodes 0xffffffffffffffff target 7 group116_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 14 [], .cut 2 []] (by decide +kernel)

def nodeState121 : Position := ([0xffffffff, 0x505000005050, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 88304527626320, 281470681808895, 5787213827046133840, 0)

def group121_0States : List Position := (readCodes 6 0x172262162371361141).map (stepNumber 0xffffffffffffffff nodeState121)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group121_0 : verifiedNodes 0xffffffffffffffff target 6 group121_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [3075], .cut 19 [3075], .cut 13 [3107], .cut 56 [], .cut 57 [], .cut 32 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound121 : excluded 0xffffffffffffffff target 7 nodeState121 :=
  joinSelected (ps := (group121_0States ++ [])) (codes := (readCodes 56 0x71e82461a82361a82392792782341661a45641545686682345641a71571545a45a71571545a71582b82371571545a45671515621a000156156000000000000927823927823000ba7715ba771570d023b8db8d023)) (by decide) (by decide) (by decide +kernel) (verified_append group121_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
