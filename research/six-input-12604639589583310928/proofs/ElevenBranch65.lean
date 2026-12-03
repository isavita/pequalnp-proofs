import ElevenBranch64

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState190 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group190_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffffffffff nodeState190)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group190_0 : verifiedNodes 0xffffffffffffffff target 5 group190_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound190 : excluded 0xffffffffffffffff target 6 nodeState190 :=
  joinSelected (ps := (group190_0States ++ [])) (codes := (readCodes 66 0x4582461a82361a82300592700541641661a45600500000545645686682345641a71571545a00520500500d71582b823715456715715a6615670d70d15600540500501570d83382370d05670d70d15670570515670d61a02361a06300573b005023166)) (by decide) (by decide) (by decide +kernel) (verified_append group190_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group189_1States : List Position := (readCodes 19 0xb65765a63663963463a53653253953453762562761561a50650950450).map (stepNumber 0xffffffffffffffff nodeState189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group189_1 : verifiedNodes 0xffffffffffffffff target 6 group189_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 31 [], .cut 28 [], .cut 31 [], .cut 51 [1060], .cut 31 [], .cut 54 [], .cut 31 [], .cut 28 [], .cut 29 [], .cut 34 [], .cut 14 [], .cut 29 [], .cut 31 [], .cut 29 [], .cut 14 [], .cut 29 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound189 : excluded 0xffffffffffffffff target 7 nodeState189 :=
  joinSelected (ps := (group189_0States ++ ([nodeState190] ++ (group189_1States ++ [])))) (codes := (readCodes 243 0x4586461a61a82369c61c82361a61a86469c69a82300500592708708592700500582308700745661a41600000041600061a61a4560004564560050050000000000000050054560004564d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00500571520d20571500500545a20d00d797823795715a2b715715823715797a2b717ba7456456715a6e715715456715ba7a6ea6615600015670d61a70d70d00070d15661a15615600500570d41540570d00500515641501578f82378d70dc3370d70d82370d78fc3370f15686605670d45670d70d86670d15645615670dba7705156715705156ba715670d71570d0e461a61a0a3e3a0a30a361a61a0e4e3ae1a0a30050050000008050000050050a30000a30a30000231668230231660001660a38230a31664569050a38669050a3456456166866c562ab7157150a3ba70a30a37157152abba7c5a4b370d70d0a3a7a0a30a370d70d4b3a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group189_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState190] from ⟨nodeBound190, True.intro⟩) (verified_append group189_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group188_1States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffffffffff nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_1 : verifiedNodes 0xffffffffffffffff target 7 group188_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

def nodeState191 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 1085102593918590815, 1347440720, 1085102592571150095, 1)

def group191_0States : List Position := (readCodes 9 0x274074364164064273073260160).map (stepNumber 0xffffffffffffffff nodeState191)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group191_0 : verifiedNodes 0xffffffffffffffff target 6 group191_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 69 [], .cut 31 [], .cut 14 [], .cut 28 [], .cut 29 [], .cut 18 [], .cut 31 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound191 : excluded 0xffffffffffffffff target 7 nodeState191 :=
  joinSelected (ps := (group191_0States ++ [])) (codes := (readCodes 101 0x92661a61c61a69a82392792782361a00061a00000000000082392782392700061a00000582392782392745641a71571545a45a71571545a795715715717ba7715715ba771545a45a71515670d70d15615670d70d15678d70d70d70f15670d70d15670d25a25a70d70570515670d61a0a361ae1a0a30000000a30230231660a39059050a31661660a30a31667150a3715c5a70d0a370da5a)) (by decide) (by decide) (by decide +kernel) (verified_append group191_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group188_2States : List Position := (readCodes 14 0xb70770370b60760360b50750350a50950550150850).map (stepNumber 0xffffffffffffffff nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_2 : verifiedNodes 0xffffffffffffffff target 7 group188_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 12 [], .cut 31 [], .cut 22 [], .cut 22 [], .cut 95 [3074], .cut 31 [], .cut 43 [], .cut 18 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 []] (by decide +kernel)

def nodeState192 : Position := ([0x50505050, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x50505050ffffffff, 0x5555555555555555], 5787213829993660415, 4294967295, 5787213827046133840, 1)

def nodeState193 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x50505050afafafaf, 0x5555555555555555], 5787213828646219695, 1347440720, 5787213829993660415, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound193 : excluded 0xffffffffffffffff target 6 nodeState193 :=
  joinSelected (ps := []) (codes := (readCodes 180 0xe4d16d16905e3a905905d161450e4e3a145864d16d1682369cd18823d16d1686469c69a823905905927b8f907927905905823b8fb8d45661a416805d1680580561a805456d168458050a30054569050054560a34568059058054d88238078059278058058238054d89274d645ad16d1671561a715715d1671545a61af1671590590545ab0d90d45a905905715b0db05797823795715a2b715715823715797a2b71771580580545aa0d80d45a805805715a0da051561e715670dd1670d70d1e770d156d1615670d905905156d1591515690590570dd15d0578f82378d70dc3370d70d82370d78fc3370f70d80580525ac1581525a80580570dc15c0570dba7705156715705156ba715670d71570d)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group192_0States : List Position := (readCodes 2 0xb50750).map (stepNumber 0xffffffffffffffff nodeState192)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group192_0 : verifiedNodes 0xffffffffffffffff target 6 group192_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound192 : excluded 0xffffffffffffffff target 7 nodeState192 :=
  joinSelected (ps := ([nodeState193] ++ (group192_0States ++ []))) (codes := (readCodes 183 0xe4d16d160a3e3a0a30a3d16d160e4e3ae1a864d16d1682369cd18823d16d1686469c69a8231660239270a30239271661668230a30a345661a4160a7d164160a761a61a456d164568660a30a34561664564560a3456866166c564d88234584569274564568234564d89274d645ad16d1671561a715715d1671545a61af16c7a0a30a37152ab7157150a3715c7a2abc5a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e7151561e715670dd1670d70d1e770d156d16156a7a0a30a370d4b370d70d0a370da7a4b3a5a78f82378d70dc3370d70d82370d78fc3370f70d86670d25a45605625a86625a70d45670d70dba7705156715705156ba715670d71570d000000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState193] from ⟨nodeBound193, True.intro⟩) (verified_append group192_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
