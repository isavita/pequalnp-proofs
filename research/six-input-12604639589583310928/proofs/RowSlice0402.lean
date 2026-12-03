import RowSlice0401

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group965_2States : List Position := (readCodes 9 0x964564164864464064b54a54654).map (stepNumber 0xffffffffcccccccc nodeState965)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group965_2 : verifiedNodes 0xffffffffcccccccc target 7 group965_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [3077], .cut 16 [1058, 3109], .cut 1 [3077], .cut 9 [3077], .cut 72 [1091], .cut 9 [3077], .cut 9 [2115], .cut 9 [2115], .cut 72 [1091]] (by decide +kernel)

def nodeState974 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xaaa0aaa0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 768438411895508172, 1152657617735912652, 6148914689804861440, 2)

def group974_0States : List Position := (readCodes 24 0xb63a63963863b53a53953853b43a43943843732632532432731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState974)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group974_0 : verifiedNodes 0xffffffffcccccccc target 6 group974_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [69], .cut 36 [], .cut 8 [2117], .cut 36 [], .cut 53 [131], .cut 217 [2116], .cut 53 [3203], .cut 217 [68], .cut 8 [2051], .cut 193 [3077, 2051], .cut 8 [3], .cut 26 [3139], .cut 8 [3077, 2051], .cut 8 [], .cut 8 [], .cut 36 [3141], .cut 1 [2049], .cut 16 [1058, 3109, 2049], .cut 66 [1091, 3110, 2049], .cut 1 [1], .cut 129 [69], .cut 8 [1026], .cut 8 [2050], .cut 51 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound974 : excluded 0xffffffffcccccccc target 7 nodeState974 :=
  joinSelected (ps := (group974_0States ++ [])) (codes := (readCodes 84 0x864b2e8648231c71c7823b2e8238641c71c70001c71c70003cf3cf0001c71c70003cf3cf000864864000823823000864864000823823000087087000bab28f000087087000babbabba70007974dc0007974dc0004dcba7000ba778f00078f1d80001d81d80001d878f00078fb8f000b8f0e40000a30e40000e4b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group974_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group965_3States : List Position := (readCodes 17 0xb76776775575765665565465b74a74974874b64764364a64664).map (stepNumber 0xffffffffcccccccc nodeState965)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group965_3 : verifiedNodes 0xffffffffcccccccc target 7 group965_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [3077], .cut 72 [1091], .cut 9 [], .cut 9 [2115], .cut 9 [3077], .cut 79 [3077], .cut 27 [1029], .cut 27 [1029], .cut 18 [2144], .cut 1 [1091, 34], .cut 66 [1091, 3110], .cut 1 [1091, 2082], .cut 64 [1091, 3110], .cut 66 [1091, 3110], .cut 64 [1091, 3110], .cut 72 [1091], .cut 1 [5, 1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound965 : excluded 0xffffffffcccccccc target 8 nodeState965 :=
  joinSelected (ps := (group965_0States ++ ([nodeState966] ++ ([nodeState969] ++ (group965_1States ++ ([nodeState972] ++ (group965_2States ++ ([nodeState974] ++ (group965_3States ++ []))))))))) (codes := (readCodes 171 0x9268640008648231c71c78230008238641c71c78640008648230008238230008238640008640001c71c70003cf3cf0001c71c70003cf3cf0000000000000000000000000000000000000008238230000000000008238230000000004d869c4980871c708708769c0874d81c70c708700008700000000000000000008700008708782308786692786686682382308792708700000028f4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc0004dc0000000000000000004dc0004dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078f3f00003f00e40000e40e40000e43f00003f0)) (by decide) (by decide) (by decide +kernel) (verified_append group965_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState966] from ⟨nodeBound966, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState969] from ⟨nodeBound969, True.intro⟩) (verified_append group965_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState972] from ⟨nodeBound972, True.intro⟩) (verified_append group965_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState974] from ⟨nodeBound974, True.intro⟩) (verified_append group965_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group949_3States : List Position := (readCodes 15 0xc62f52752e52652d52552c52452f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_3 : verifiedNodes 0xffffffffcccccccc target 8 group949_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3077], .cut 189 [], .cut 1 [3077], .cut 1 [3077], .cut 40 [3077], .cut 1 [3077], .cut 41 [], .cut 41 [3077], .cut 9 [], .cut 72 [], .cut 41 [], .cut 56 [3077], .cut 9 [], .cut 9 [3077], .cut 41 [3077]] (by decide +kernel)

def nodeState975 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group975_0States : List Position := (readCodes 13 0x453b72772b62662771671571471770670570470).map (stepNumber 0xffffffffcccccccc nodeState975)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group975_0 : verifiedNodes 0xffffffffcccccccc target 7 group975_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 218 [1027], .cut 36 [], .cut 36 [2144], .cut 56 [3077], .cut 3 [4, 3110], .cut 45 [1029], .cut 3 [2052, 3110], .cut 108 [3077], .cut 56 [3077], .cut 106 [1029], .cut 1 [3075, 3110], .cut 106 [1029], .cut 26 [1027]] (by decide +kernel)

def nodeState976 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group976_0States : List Position := (readCodes 4 0x74363063353).map (stepNumber 0xffffffffcccccccc nodeState976)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group976_0 : verifiedNodes 0xffffffffcccccccc target 6 group976_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [3075, 2150], .cut 46 [2117], .cut 27 [2117], .cut 64 [34, 1060]] (by decide +kernel)

def nodeState977 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x55ff55ff44cc44cc], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound977 : excluded 0xffffffffcccccccc target 6 nodeState977 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x3cfa6c823823a6c8631c78231c7087087823866797a2382379778f2dc2dc78f9070a3b8f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group976_1States : List Position := (readCodes 5 0x376276176076175).map (stepNumber 0xffffffffcccccccc nodeState976)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group976_1 : verifiedNodes 0xffffffffcccccccc target 6 group976_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1027, 1059], .cut 46 [2117], .cut 8 [1026], .cut 27 [2117], .cut 56 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound976 : excluded 0xffffffffcccccccc target 7 nodeState976 :=
  joinSelected (ps := (group976_0States ++ ([nodeState977] ++ (group976_1States ++ [])))) (codes := (readCodes 42 0x1c79260001c73cf000823823000a6c823823a6c8241c78231c7087000babbab0000001c7bab1c7797ba7ba779778f2dc2dc78f1e80a3b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group976_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState977] from ⟨nodeBound977, True.intro⟩) (verified_append group976_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group975_1States : List Position := (readCodes 25 0xb76776b75775375b65765774674574474764564754654554454773673573473763563753653).map (stepNumber 0xffffffffcccccccc nodeState975)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group975_1 : verifiedNodes 0xffffffffcccccccc target 7 group975_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1027], .cut 72 [1120], .cut 27 [1029, 3108], .cut 18 [1120], .cut 46 [], .cut 27 [1029], .cut 46 [], .cut 27 [1029], .cut 1 [1, 1060], .cut 66 [1027, 3110], .cut 1 [2049, 1060], .cut 64 [3077, 1060], .cut 66 [3077, 1060], .cut 64 [3077, 1060], .cut 1 [3077], .cut 1 [3077, 1060], .cut 1 [3077], .cut 16 [1026, 3109], .cut 72 [1120], .cut 1 [5, 1060], .cut 56 [5], .cut 72 [1120], .cut 56 [5], .cut 1 [2051, 3110], .cut 56 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound975 : excluded 0xffffffffcccccccc target 8 nodeState975 :=
  joinSelected (ps := (group975_0States ++ ([nodeState976] ++ (group975_1States ++ [])))) (codes := (readCodes 126 0x3cf000000000000000926a6c000a6c823000823823000823a6c000a6c8640008648231c71c78230008238641c71c7864000864823000823823000823864000864a6e000a6e087000087087000087a6e000a6e4d80004980871c70870870000874d81c70c7087000087bab000babbab000bab0870000870878230878669278668668238230879270870000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec0e40000e40e40000e42ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group975_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState976] from ⟨nodeBound976, True.intro⟩) (verified_append group975_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

def group949_4States : List Position := (readCodes 8 0xc53453f43e43d43c43f62e62).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_4 : verifiedNodes 0xffffffffcccccccc target 8 group949_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3077], .cut 154 [], .cut 24 [3077], .cut 24 [3077], .cut 25 [3077], .cut 24 [3077], .cut 26 [], .cut 26 [3077]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
