import ElevenBranch21

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group68_1States : List Position := (readCodes 2 0xb76776).map (stepNumber 0xffffffffffffffff nodeState68)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group68_1 : verifiedNodes 0xffffffffffffffff target 7 group68_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 65 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound68 : excluded 0xffffffffffffffff target 8 nodeState68 :=
  joinSelected (ps := (group68_0States ++ (group68_1States ++ []))) (codes := (readCodes 102 0x34d8641451458231c71c58231451458641c7147823000823a2b000a2ba2b000a2b823000823866000826bab145145bab000bab866145145866000866bab000babbab000bab866000866bab823823866927866866823823bab92792300000071515600015670d00070d70d00070d1560001560a30000a32ab0002ab2ab0002ab0a30000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group68_0 (verified_append group68_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group59_7States : List Position := (readCodes 5 0xc64f54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_7 : verifiedNodes 0xffffffffffffffff target 8 group59_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState69 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def group69_0States : List Position := (readCodes 32 0xb73773373673573873473073772672572472b71771371671571871471071b70770370a70670270970570170870470070).map (stepNumber 0xffffffffffffffff nodeState69)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group69_0 : verifiedNodes 0xffffffffffffffff target 7 group69_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 28 [], .cut 88 [2117], .cut 18 [], .cut 18 [], .cut 29 [], .cut 29 [], .cut 28 [], .cut 29 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 28 [], .cut 88 [2117], .cut 18 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 80 [], .cut 13 [], .cut 80 [], .cut 13 [], .cut 98 [2117], .cut 65 [], .cut 88 [2117], .cut 82 [], .cut 65 [], .cut 87 [2117], .cut 82 [], .cut 88 [2117]] (by decide +kernel)

def group69_1States : List Position := (readCodes 14 0xb76776b75775375675575875475075b74774b64664).map (stepNumber 0xffffffffffffffff nodeState69)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group69_1 : verifiedNodes 0xffffffffffffffff target 7 group69_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [], .cut 88 [2117], .cut 14 [], .cut 88 [2117], .cut 83 [], .cut 33 [], .cut 83 [], .cut 22 [], .cut 33 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound69 : excluded 0xffffffffffffffff target 8 nodeState69 :=
  joinSelected (ps := (group69_0States ++ (group69_1States ++ []))) (codes := (readCodes 84 0x14500000000082300082382300082300000000086461a61a82369c61c82361a61a86469c69a00000086600061a61abab000bab00000000071500071571500071500000000015600015670d00070d70d00070d1560001560000000000a30000a30a30000a3000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group69_0 (verified_append group69_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group59_8States : List Position := (readCodes 1 0xe64).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_8 : verifiedNodes 0xffffffffffffffff target 8 group59_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

def nodeState70 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group70_0States : List Position := (readCodes 32 0x565465964564763663563463762662562462761a61661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffffffffff nodeState70)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group70_0 : verifiedNodes 0xffffffffffffffff target 7 group70_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 28 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 29 [], .cut 28 [], .cut 29 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 28 [], .cut 69 [], .cut 18 [], .cut 80 [], .cut 13 [], .cut 80 [], .cut 13 [], .cut 65 [], .cut 82 [], .cut 65 [], .cut 82 [], .cut 14 [], .cut 88 [2117], .cut 33 [], .cut 22 []] (by decide +kernel)

def group70_1States : List Position := (readCodes 4 0xb76776765665).map (stepNumber 0xffffffffffffffff nodeState70)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group70_1 : verifiedNodes 0xffffffffffffffff target 7 group70_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 22 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound70 : excluded 0xffffffffffffffff target 8 nodeState70 :=
  joinSelected (ps := (group70_0States ++ (group70_1States ++ []))) (codes := (readCodes 78 0x14586461a61a82369c61c82361a61a86469c69a823000823927000927927000927823000823000000bab45a00045a71500071571500071545a00045a15600015670d00070d70d00070d1560001560a30000a30000000000000000000a30000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group70_0 (verified_append group70_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group59_9States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_9 : verifiedNodes 0xffffffffffffffff target 8 group59_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 83 [], .cut 14 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound59 : excluded 0xffffffffffffffff target 9 nodeState59 :=
  joinSelected (ps := (group59_0States ++ ([nodeState60] ++ (group59_1States ++ ([nodeState61] ++ (group59_2States ++ ([nodeState62] ++ (group59_3States ++ ([nodeState63] ++ ([nodeState64] ++ (group59_4States ++ ([nodeState65] ++ (group59_5States ++ ([nodeState66] ++ (group59_6States ++ ([nodeState68] ++ (group59_7States ++ ([nodeState69] ++ (group59_8States ++ ([nodeState70] ++ (group59_9States ++ []))))))))))))))))))))) (codes := (readCodes 268 0x8641451450008231c71c50008231451450008641c714700086661a61a000bab145145000bab61a61a000866145145000bab823823000866927866000866823823000bab92792300045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071586671500045abab45a00045a86645a000715bab71500015614514500070d61a70d00070d14514500015661a15500078f82378d00070dc3370d00070d82370d00078fc3370f00070d86670d00025ac7625a00025a86625a00070dc7670d00070dba7705000156715705000156ba715600070d71570d0000e41451450000a39260a30000a31451450000e4926e1a0000a30000230000008230230000000000000000a38230a300000000006600000014514500000061a61a00000014514500000061a61a00000000000000000082382300000000000000000082382300000000000500000071571500000045a45a00000071571500000045a45a00000070d70d00000025a25a00000070d70d00000025a25a000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group59_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState60] from ⟨nodeBound60, True.intro⟩) (verified_append group59_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState61] from ⟨nodeBound61, True.intro⟩) (verified_append group59_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState62] from ⟨nodeBound62, True.intro⟩) (verified_append group59_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState63] from ⟨nodeBound63, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState64] from ⟨nodeBound64, True.intro⟩) (verified_append group59_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState65] from ⟨nodeBound65, True.intro⟩) (verified_append group59_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState66] from ⟨nodeBound66, True.intro⟩) (verified_append group59_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState68] from ⟨nodeBound68, True.intro⟩) (verified_append group59_7 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState69] from ⟨nodeBound69, True.intro⟩) (verified_append group59_8 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState70] from ⟨nodeBound70, True.intro⟩) (verified_append group59_9 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))))))))))))))


end SixInput128114.RootEleven
