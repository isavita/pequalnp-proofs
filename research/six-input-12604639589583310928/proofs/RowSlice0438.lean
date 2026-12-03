import RowSlice0437

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1117_2States : List Position := (readCodes 5 0x551c51451f50750).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_2 : verifiedNodes 0xffffffffcccccccc target 8 group1117_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [], .cut 18 [], .cut 6 [4], .cut 33 [3074], .cut 34 []] (by decide +kernel)

def nodeState1183 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5050ffff4040cccc, 0x5555555544444444], 5787406992930819276, 281470681795788, 5787213826776645696, 1)

def group1183_0States : List Position := (readCodes 16 0x452b71771371571871b61761b51751351651760660560460).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_0 : verifiedNodes 0xffffffffcccccccc target 7 group1183_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074], .cut 7 [3074], .cut 0 [3074], .cut 7 [3074], .cut 226 [1026], .cut 34 [], .cut 34 [], .cut 34 [2112], .cut 26 [3076], .cut 34 [2112], .cut 34 [2112], .cut 26 [1028], .cut 34 [2112], .cut 34 [2112], .cut 34 [2112], .cut 8 [3074, 1029]] (by decide +kernel)

def nodeState1184 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050ffff4040cccc, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1184_0States : List Position := (readCodes 8 0x365265165065352052361061).map (stepNumber 0xffffffffcccccccc nodeState1184)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1184_0 : verifiedNodes 0xffffffffcccccccc target 6 group1184_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 1029], .cut 34 [3172], .cut 184 [3074], .cut 42 [67], .cut 3 [3074], .cut 184 [3074, 1029], .cut 4 [], .cut 8 [3172]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1184 : excluded 0xffffffffcccccccc target 7 nodeState1184 :=
  joinSelected (ps := (group1184_0States ++ [])) (codes := (readCodes 57 0x1c73cf1c769c1c769c1c769c0000000000008241c78231c7a2b823823a2bc33823823c334980870870c7a6e08708728f4d80870874970878668230871c77971c71cf4dc00079779700000078f78f0002abb8fb8f2ab)) (by decide) (by decide) (by decide +kernel) (verified_append group1184_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1183_1States : List Position := (readCodes 1 0x652).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_1 : verifiedNodes 0xffffffffcccccccc target 7 group1183_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 1029]] (by decide +kernel)

def nodeState1185 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5050ffff4040cccc, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1185_0States : List Position := (readCodes 4 0x262162351051).map (stepNumber 0xffffffffcccccccc nodeState1185)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1185_0 : verifiedNodes 0xffffffffcccccccc target 6 group1185_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 3076], .cut 34 [], .cut 43 [3074, 3076], .cut 8 [3172, 3107]] (by decide +kernel)

def nodeState1186 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5050ffff4040cccc, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1186 : excluded 0xffffffffcccccccc target 6 nodeState1186 :=
  joinSelected (ps := []) (codes := (readCodes 28 0x1c73cf8231c7823c33823c331c769c1c769c08786628f0874dc82b79779782378f78fd270a3b0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1185_1States : List Position := (readCodes 2 0x365254).map (stepNumber 0xffffffffcccccccc nodeState1185)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1185_1 : verifiedNodes 0xffffffffcccccccc target 6 group1185_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 1029], .cut 102 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1185 : excluded 0xffffffffcccccccc target 7 nodeState1185 :=
  joinSelected (ps := (group1185_0States ++ ([nodeState1186] ++ (group1185_1States ++ [])))) (codes := (readCodes 48 0x1c769c1c769c3cf0008241c78231c7c33823823c338230000008234980870870c74d808708749728f0878668230871c73c71c74dc4dc0000004dc79700078f78f0000a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1185_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1186] from ⟨nodeBound1186, True.intro⟩) (verified_append group1185_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1183_2States : List Position := (readCodes 3 0x662562462).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_2 : verifiedNodes 0xffffffffcccccccc target 7 group1183_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074], .cut 43 [3074], .cut 184 [3074]] (by decide +kernel)

def nodeState1187 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000ff004000cc00, 0x5050505040404040, 0x5555555544444444], 5764887899573111808, 71777214291247308, 5787406992930819276, 3)

def group1187_0States : List Position := (readCodes 7 0x375175365265165065172).map (stepNumber 0xffffffffcccccccc nodeState1187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1187_0 : verifiedNodes 0xffffffffcccccccc target 6 group1187_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [2112], .cut 8 [3074], .cut 3 [3074, 1029], .cut 4 [], .cut 8 [], .cut 3 [3074, 1061], .cut 26 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1187 : excluded 0xffffffffcccccccc target 7 nodeState1187 :=
  joinSelected (ps := (group1187_0States ++ [])) (codes := (readCodes 46 0x1c700069c00069c00000000000082469c82369c823927927823823a2ba2b82349869c4d80874d8a6ea6e4d84d88668234d849c49c0004dc7971d878f78f1d80a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1187_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1183_3States : List Position := (readCodes 1 0x572).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_3 : verifiedNodes 0xffffffffcccccccc target 7 group1183_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [2112]] (by decide +kernel)

def nodeState1188 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5050ffff4040cccc, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1188_0States : List Position := (readCodes 4 0x376176175371).map (stepNumber 0xffffffffcccccccc nodeState1188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1188_0 : verifiedNodes 0xffffffffcccccccc target 6 group1188_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112], .cut 41 [3074, 1029], .cut 41 [3074, 1061], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1188 : excluded 0xffffffffcccccccc target 7 nodeState1188 :=
  joinSelected (ps := (group1188_0States ++ [])) (codes := (readCodes 43 0x69c00069c1c73cf0001c7d3682369ca2b69cc33823823c338231c79261c74986a069c49849882682649808749882682349879700078f78f69c69cb8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1188_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1183_4States : List Position := (readCodes 25 0x176876b75775b65765365764664564464754654554454a73673973473763663563463953553).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_4 : verifiedNodes 0xffffffffcccccccc target 7 group1183_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [3140], .cut 27 [3140], .cut 1 [68, 3107], .cut 27 [], .cut 1 [3140, 3107], .cut 6 [3074, 1029], .cut 26 [1028], .cut 27 [3140], .cut 26 [1028], .cut 26 [1028], .cut 64 [3074, 1029], .cut 16 [3073, 1028], .cut 64 [3074, 1029], .cut 64 [3074, 1029], .cut 48 [3074], .cut 48 [3074, 1029], .cut 48 [3074], .cut 16 [3073, 1028], .cut 6 [2052], .cut 6 [2052, 3107], .cut 226 [1026], .cut 26 [1028], .cut 26 [1028], .cut 6 [3074], .cut 1 [3074, 1061]] (by decide +kernel)

def group1183_5States : List Position := (readCodes 6 0xb76776376a76976576).map (stepNumber 0xffffffffcccccccc nodeState1183)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1183_5 : verifiedNodes 0xffffffffcccccccc target 7 group1183_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1028], .cut 1 [3074, 1061], .cut 1 [2052, 3107], .cut 6 [2, 3107], .cut 26 [1028], .cut 6 [2, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1183 : excluded 0xffffffffcccccccc target 8 nodeState1183 :=
  joinSelected (ps := (group1183_0States ++ ([nodeState1184] ++ (group1183_1States ++ ([nodeState1185] ++ (group1183_2States ++ ([nodeState1187] ++ (group1183_3States ++ ([nodeState1188] ++ (group1183_4States ++ (group1183_5States ++ []))))))))))) (codes := (readCodes 183 0x69c69c00000000000069c69c0000001c7000000000864e3a82482369c69c823e3a82386469c69cc33000c33823000823823000823c33000c3382300082392700092792700092782300082300000049800069c69c4d80004d84d80004d88660008668660008664d80004d80000000874d88234d88669278668668238234d89274d84dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc4dc0004dc7970007977970007974dc0004dc797823797c7aa2b82bc7a823823797a2b7977974d87974dca6e4dc4dc4d84d8797a6e79700000000078f69c78f78f00078f00069c69c0000001d800000000078f00078f4b30004b3b8f000b8fb8f000b8f4b30004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group1183_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1184] from ⟨nodeBound1184, True.intro⟩) (verified_append group1183_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1185] from ⟨nodeBound1185, True.intro⟩) (verified_append group1183_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1187] from ⟨nodeBound1187, True.intro⟩) (verified_append group1183_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1188] from ⟨nodeBound1188, True.intro⟩) (verified_append group1183_4 (verified_append group1183_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
