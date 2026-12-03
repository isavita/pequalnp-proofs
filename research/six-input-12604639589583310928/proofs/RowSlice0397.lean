import RowSlice0396

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group941_2States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState941)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group941_2 : verifiedNodes 0xffffffffcccccccc target 7 group941_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [2053], .cut 16 [2052, 1091], .cut 1 [2053], .cut 79 [2053], .cut 27 [5], .cut 27 [5], .cut 55 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound941 : excluded 0xffffffffcccccccc target 8 nodeState941 :=
  joinSelected (ps := (group941_0States ++ (group941_1States ++ ([nodeState942] ++ (group941_2States ++ []))))) (codes := (readCodes 132 0x864926824823bb0823823926823864bb0863000926926000b2eb2e000926926000b2eb2e0008238230000000000008238230000000004d8e3a4d8087926087087e3a0874d89264d808782308786692786686682382308792708700000028f4dc9264dc000b2eb2e0009269264dcb2e4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078fb8f000b8f0a30000a30a30000a3b8f000b8f000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group941_0 (verified_append group941_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState942] from ⟨nodeBound942, True.intro⟩) (verified_append group941_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group908_4States : List Position := (readCodes 7 0xc63f53e53d53c53f43e43).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_4 : verifiedNodes 0xffffffffcccccccc target 8 group908_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053], .cut 189 [], .cut 1 [2053], .cut 1 [2053], .cut 40 [2053], .cut 1 [2053], .cut 41 [2053]] (by decide +kernel)

def nodeState944 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group944_0States : List Position := (readCodes 25 0x663772672572472b71771371671571871471071b70770370a70670270970570170870470070).map (stepNumber 0xffffffffcccccccc nodeState944)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group944_0 : verifiedNodes 0xffffffffcccccccc target 7 group944_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [2053], .cut 8 [1027], .cut 56 [1029], .cut 36 [], .cut 56 [1029], .cut 8 [2053], .cut 8 [2053], .cut 56 [2053], .cut 8 [1027], .cut 56 [2053], .cut 8 [1027], .cut 35 [], .cut 35 [], .cut 35 [1027], .cut 36 [], .cut 8 [2053], .cut 36 [], .cut 36 [], .cut 36 [2144], .cut 3 [2053, 37], .cut 168 [1027], .cut 3 [2053, 2085], .cut 108 [2053], .cut 56 [2053]] (by decide +kernel)

def group944_1States : List Position := (readCodes 4 0x564b73773b63).map (stepNumber 0xffffffffcccccccc nodeState944)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group944_1 : verifiedNodes 0xffffffffcccccccc target 7 group944_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [5], .cut 1 [2053, 3108], .cut 106 [5], .cut 27 [5, 3108]] (by decide +kernel)

def nodeState945 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound945 : excluded 0xffffffffcccccccc target 7 nodeState945 :=
  joinSelected (ps := []) (codes := (readCodes 27 0xb2ea2c823823a6b823927926823a2e4d84d8a6e087926797797b261d878f78f1d80a3b8fb8f0a31c7)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def group944_2States : List Position := (readCodes 12 0xb76776775675575475665465774674574474).map (stepNumber 0xffffffffcccccccc nodeState944)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group944_2 : verifiedNodes 0xffffffffcccccccc target 7 group944_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 46 [], .cut 27 [5], .cut 46 [], .cut 27 [5], .cut 64 [2053, 1060], .cut 64 [2053, 1060], .cut 1 [2053], .cut 1 [2053, 1060], .cut 1 [2053], .cut 16 [2052, 1059], .cut 1 [2053, 2084], .cut 56 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound944 : excluded 0xffffffffcccccccc target 8 nodeState944 :=
  joinSelected (ps := (group944_0States ++ (group944_1States ++ ([nodeState945] ++ (group944_2States ++ []))))) (codes := (readCodes 108 0xb2ea6c000a6c823000823823000823a6c000a6c864926824823000823823926823864000863a6e000a6e087000087087000087a6e000a6e4d80004d80879260870870000874d89264d80878230878669278668668238230879270870000004dc0009269267970007972dc0002dc78f00078f78f00078f2dc0002dc000000000b8f000b8fb8f000b8f000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group944_0 (verified_append group944_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState945] from ⟨nodeBound945, True.intro⟩) (verified_append group944_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group908_5States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_5 : verifiedNodes 0xffffffffcccccccc target 8 group908_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053]] (by decide +kernel)

def nodeState946 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group946_0States : List Position := (readCodes 18 0x574764664564464963563762662562462761661561461960560160).map (stepNumber 0xffffffffcccccccc nodeState946)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group946_0 : verifiedNodes 0xffffffffcccccccc target 7 group946_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [1029], .cut 36 [3168], .cut 41 [1029], .cut 35 [2149], .cut 36 [3173], .cut 8 [2053], .cut 36 [1125], .cut 3 [2053, 37], .cut 34 [2053], .cut 3 [2053, 2085], .cut 34 [2053], .cut 1 [2053, 1060], .cut 106 [5], .cut 26 [2053], .cut 58 [5], .cut 26 [2053], .cut 55 [2053], .cut 27 [5, 1060]] (by decide +kernel)

def nodeState947 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group947_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState947)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group947_0 : verifiedNodes 0xffffffffcccccccc target 6 group947_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound947 : excluded 0xffffffffcccccccc target 7 nodeState947 :=
  joinSelected (ps := (group947_0States ++ [])) (codes := (readCodes 26 0x926b2e000926823a2ba2b8238239279268230874dc92e9264dc1d878f78f1d80a3b8fb8f0a31c7)) (by decide) (by decide) (by decide +kernel) (verified_append group947_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group946_1States : List Position := (readCodes 8 0xb76776675475765665565465).map (stepNumber 0xffffffffcccccccc nodeState946)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group946_1 : verifiedNodes 0xffffffffcccccccc target 7 group946_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2053], .cut 16 [2052, 3107], .cut 1 [2053], .cut 1 [2053, 3108], .cut 64 [2053, 3108], .cut 64 [2053, 3108], .cut 41 [2053], .cut 1 [2053, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound946 : excluded 0xffffffffcccccccc target 8 nodeState946 :=
  joinSelected (ps := (group946_0States ++ ([nodeState947] ++ (group946_1States ++ [])))) (codes := (readCodes 93 0xb2e864926824823000823823926823864000863823000823a2b000a2ba2b000a2b8230008234d80004d80879260870870000874d89264d808700008728f00028f28f00028f0870000870878230878669278668668238230879270870000007971d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group946_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState947] from ⟨nodeBound947, True.intro⟩) (verified_append group946_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

def group908_6States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_6 : verifiedNodes 0xffffffffcccccccc target 8 group908_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2053], .cut 24 [2053], .cut 25 [2053], .cut 24 [2053], .cut 26 [2053], .cut 27 [5], .cut 46 []] (by decide +kernel)

def nodeState948 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group948_0States : List Position := (readCodes 25 0xb76776675475765665565465964564763663563463762662562462761661561461960560160).map (stepNumber 0xffffffffcccccccc nodeState948)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group948_0 : verifiedNodes 0xffffffffcccccccc target 7 group948_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [3136], .cut 36 [3136], .cut 26 [1029], .cut 35 [2117], .cut 36 [3141], .cut 26 [2053], .cut 36 [1093], .cut 6 [2053, 37], .cut 34 [2053], .cut 6 [2053, 2085], .cut 34 [2053], .cut 8 [2053], .cut 77 [5], .cut 8 [2053], .cut 55 [2053], .cut 1 [2053, 1059], .cut 27 [5], .cut 64 [2053], .cut 16 [2052, 3106], .cut 64 [2053], .cut 64 [2053, 3107], .cut 64 [2053, 3107], .cut 64 [2053, 3107], .cut 26 [2053], .cut 1 [2053, 35]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
