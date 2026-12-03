import ElevenBranch15

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group36_7States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_7 : verifiedNodes 0xffffffffffffffff target 8 group36_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

def nodeState54 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group54_0States : List Position := (readCodes 4 0x960560160460).map (stepNumber 0xffffffffffffffff nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_0 : verifiedNodes 0xffffffffffffffff target 7 group54_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 18 [], .cut 18 [], .cut 14 []] (by decide +kernel)

def nodeState55 : Position := ([0xafafafaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def group55_0States : List Position := (readCodes 15 0xb64864b43743b41841750a50950550150b40740b30830).map (stepNumber 0xffffffffffffffff nodeState55)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group55_0 : verifiedNodes 0xffffffffffffffff target 6 group55_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3234], .cut 18 [], .cut 69 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 69 [], .cut 14 [], .cut 14 [], .cut 28 [], .cut 28 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound55 : excluded 0xffffffffffffffff target 7 nodeState55 :=
  joinSelected (ps := (group55_0States ++ [])) (codes := (readCodes 234 0x86461a61a82369c61c82361a61a86469c69a00061a61a90592690590561a905000926926b8f823b8d905927905905823905b8f92790745661a41680592680580561a8054569268454d88238078059278058058238054d89274d600000086645a92641a71561a71571592671545a61a45a797823795715a2b715715823715797a2b717ba7905905715b0db05715905905ba7b0d90d71580580545aa0d80d45a805805715a0da0515692615670d61a70d70d92670d15661a15678f82378d70dc3370d70d82370d78fc3370f00090590570dd15d0570d905905000d1591570d80580525ac1581525a80580570dc15c0570dba7705156715705156ba715670d71570d0e461a61a0a39260a30a361a1450e49261450a30000230008230230000000000a38230a30000001660004560050a38050050a34564560008058052ab45a45a0a37157150a345a45a2ab7157154b31561560a370d70d0a31561564b370d70d)) (by decide) (by decide) (by decide +kernel) (verified_append group55_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group54_1States : List Position := (readCodes 32 0x874474074b64764364a64664264964564164864464064b54a54954854963563762662562462761661561461760a60660).map (stepNumber 0xffffffffffffffff nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_1 : verifiedNodes 0xffffffffffffffff target 7 group54_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 69 [], .cut 18 [], .cut 2 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 65 [], .cut 82 [], .cut 65 [], .cut 82 [], .cut 14 [], .cut 88 [1093], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 16 [], .cut 14 [], .cut 31 [], .cut 18 [], .cut 18 [], .cut 29 [], .cut 88 [], .cut 14 [], .cut 69 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 39 [5], .cut 14 [], .cut 31 []] (by decide +kernel)

def group54_2States : List Position := (readCodes 11 0xb76776765665565465b74a74674274974).map (stepNumber 0xffffffffffffffff nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_2 : verifiedNodes 0xffffffffffffffff target 7 group54_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 88 [], .cut 14 [], .cut 29 [], .cut 31 [], .cut 33 [], .cut 22 [], .cut 33 [], .cut 22 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound54 : excluded 0xffffffffffffffff target 8 nodeState54 :=
  joinSelected (ps := (group54_0States ++ ([nodeState55] ++ (group54_1States ++ (group54_2States ++ []))))) (codes := (readCodes 102 0x14586461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300061a61a00000000000061a61a00000000000000000000000000000000000000000000000082382300092792700082382300092792700000000545a00045a71500071571500071545a00045a15600015670d00070d70d00070d1560001560a30000a30000000000000000000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group54_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState55] from ⟨nodeBound55, True.intro⟩) (verified_append group54_1 (verified_append group54_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group36_8States : List Position := (readCodes 8 0xf54b54e54a54d54954c54854).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_8 : verifiedNodes 0xffffffffffffffff target 8 group36_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 14 [], .cut 90 [], .cut 18 [], .cut 47 [], .cut 14 [], .cut 45 [], .cut 18 []] (by decide +kernel)

def nodeState56 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 361700865537824085, 1085102596613472255, 6148914691236517205, 0)

def group56_0States : List Position := (readCodes 13 0x631d31531c31431f30730e30630d30530c30430).map (stepNumber 0xffffffffffffffff nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_0 : verifiedNodes 0xffffffffffffffff target 7 group56_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 60 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 29 [], .cut 55 [], .cut 20 [], .cut 31 [], .cut 2 [], .cut 31 [], .cut 19 [], .cut 70 [1092, 32], .cut 2 []] (by decide +kernel)

def nodeState57 : Position := ([0xffffffff, 0xfafa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 275951648811690, 281470681808895, 361700865537824085, 2)

def group57_0States : List Position := (readCodes 2 0x342141).map (stepNumber 0xffffffffffffffff nodeState57)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group57_0 : verifiedNodes 0xffffffffffffffff target 6 group57_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound57 : excluded 0xffffffffffffffff target 7 nodeState57 :=
  joinSelected (ps := (group57_0States ++ [])) (codes := (readCodes 72 0x86482382386445600500545600700500508561a82386482386400545600545645a71571545a79571571571700500d00520545a71571545a92670d70dd3678d70d70d70f005015005405000926d36926d36864823864823866005866005000ba7715ba77151560a30e40e40a3)) (by decide) (by decide) (by decide +kernel) (verified_append group57_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
