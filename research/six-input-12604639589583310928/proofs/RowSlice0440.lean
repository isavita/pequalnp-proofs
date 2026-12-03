import RowSlice0439

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1196 : excluded 0xffffffffcccccccc target 7 nodeState1196 :=
  joinSelected (ps := (group1196_0States ++ [])) (codes := (readCodes 34 0x7a069c00069c82369ca2b69c8239279278234986a069c49849749882682349879700078f78f69c00069c00069c69cb8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1196_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1189_4States : List Position := (readCodes 12 0xb76776765665565465a74674974474964564).map (stepNumber 0xffffffffcccccccc nodeState1189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1189_4 : verifiedNodes 0xffffffffcccccccc target 7 group1189_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2052, 1059], .cut 27 [68], .cut 26 [2052], .cut 27 [68], .cut 26 [2052], .cut 26 [2052], .cut 64 [3074, 2053], .cut 16 [3073, 2052], .cut 64 [3074, 2053], .cut 64 [3074, 2053], .cut 26 [2052], .cut 6 [2052, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1189 : excluded 0xffffffffcccccccc target 8 nodeState1189 :=
  joinSelected (ps := (group1189_0States ++ ([nodeState1190] ++ (group1189_1States ++ (group1189_2States ++ ([nodeState1192] ++ (group1189_3States ++ ([nodeState1193] ++ ([nodeState1195] ++ ([nodeState1196] ++ (group1189_4States ++ []))))))))))) (codes := (readCodes 180 0x7a0864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082300000049800069c69c4d80004d80000004974d88234d88669278668668238234d89274d84dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc797823797c7aa2b82bc7a823823797a2b7977974d87974dca6e4dc4dc4d84d8797a6e79700000000078f69c78f78f00078f00069c69c00000000000000000000069c69c00000000000069c69c0000000000008238230009279270008238230009279270008668660004d84d80008668660004d84d80000000000007977970000000000007977970000001d8b8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1189_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1190] from ⟨nodeBound1190, True.intro⟩) (verified_append group1189_1 (verified_append group1189_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1192] from ⟨nodeBound1192, True.intro⟩) (verified_append group1189_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1193] from ⟨nodeBound1193, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1195] from ⟨nodeBound1195, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1196] from ⟨nodeBound1196, True.intro⟩) (verified_append group1189_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))

def group1117_4States : List Position := (readCodes 5 0x552c52452f51751).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_4 : verifiedNodes 0xffffffffcccccccc target 8 group1117_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 34 [2112], .cut 8 [], .cut 8 [3074], .cut 77 []] (by decide +kernel)

def nodeState1197 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1197_0States : List Position := (readCodes 25 0x763663563463953553b72772372572872b62762b52752352652761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState1197)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1197_0 : verifiedNodes 0xffffffffcccccccc target 7 group1197_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [3074], .cut 9 [3074], .cut 69 [3074], .cut 9 [3074], .cut 4 [3074], .cut 43 [3074], .cut 4 [3074], .cut 108 [2112], .cut 184 [3074], .cut 77 [], .cut 80 [3074], .cut 77 [1026], .cut 8 [3074], .cut 77 [1026], .cut 41 [3074, 1028], .cut 184 [3074], .cut 77 [1026], .cut 80 [3074], .cut 77 [1026], .cut 27 [3139], .cut 27 [3139], .cut 1 [67, 3107], .cut 27 [], .cut 1 [3139, 3107], .cut 8 [3074]] (by decide +kernel)

def group1197_1States : List Position := (readCodes 25 0xb76776376a76976576176876b75775b65765365764664564464754654554454a73673973473).map (stepNumber 0xffffffffcccccccc nodeState1197)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1197_1 : verifiedNodes 0xffffffffcccccccc target 7 group1197_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1027], .cut 27 [3139], .cut 26 [1027], .cut 26 [1027], .cut 64 [3074, 1028], .cut 16 [3073, 1027], .cut 64 [3074, 1028], .cut 64 [3074, 1028], .cut 1 [3074], .cut 1 [3074, 1028], .cut 1 [3074], .cut 16 [3073, 1027], .cut 8 [], .cut 8 [3074], .cut 184 [3074], .cut 26 [1027], .cut 26 [1027], .cut 41 [3074], .cut 1 [3074, 1060], .cut 184 [3074], .cut 1 [3074, 1060], .cut 1 [2051, 3107], .cut 26 [], .cut 26 [1027], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1197 : excluded 0xffffffffcccccccc target 8 nodeState1197 :=
  joinSelected (ps := (group1197_0States ++ (group1197_1States ++ []))) (codes := (readCodes 135 0x69c69c00000000000069c69c0000001c7000000000864e3a82482369c69c823e3a82386469c69ca2b000a2b823000823823000823a2b000a2b82300082392700092792700092782300082300000049800069c69c4d80004d8a6e000a6e4d80004d84d80004d8a6e000a6e0000000874d88234d88669278668668238234d89274d800000000079769c79779700079700069c69c0000004dc0000000007970007972dc0002dc78f00078f78f00078f2dc0002dc2ab0002abb8f000b8fb8f000b8f2ab0002ab)) (by decide) (by decide) (by decide +kernel) (verified_append group1197_0 (verified_append group1197_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))

def group1117_5States : List Position := (readCodes 3 0x752e52652).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_5 : verifiedNodes 0xffffffffcccccccc target 8 group1117_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 184 [3074], .cut 55 []] (by decide +kernel)

def nodeState1198 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5050505040404040, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1198_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffcccccccc nodeState1198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1198_0 : verifiedNodes 0xffffffffcccccccc target 7 group1198_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3074], .cut 9 [3074]] (by decide +kernel)

def nodeState1199 : Position := ([0x8ccc8ccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 2362215628, 3435973836, 5764695485038215168, 2)

def nodeState1200 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338ccc8ccc, 0x5050505040404040, 0x5555555544444444], 3689348816245132492, 2362215628, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1200 : excluded 0xffffffffcccccccc target 6 nodeState1200 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x1c769c82369c86382392792782349869c4d80878234d84d892749c49cba74dc4dcba7ba74dc7977974dca234d84dc4d8a661d878f78f1d81d878f78f1d878f1d81d878f78f0d82dc78f78f1d81d878f69c907907e1c1e69079071e6b8f907907b0f9070e64d8907b07907907b8fd07907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1199_0States : List Position := (readCodes 6 0x361061360260160060).map (stepNumber 0xffffffffcccccccc nodeState1199)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1199_0 : verifiedNodes 0xffffffffcccccccc target 6 group1199_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 36 [3141], .cut 8 [3074, 2054], .cut 8 [3074], .cut 62 [], .cut 18 [2144, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1199 : excluded 0xffffffffcccccccc target 7 nodeState1199 :=
  joinSelected (ps := ([nodeState1200] ++ (group1199_0States ++ []))) (codes := (readCodes 83 0x1c782469c82369c82392792782349869c4d80874d88668234d849c49cba74dc4dcba7ba74dc4dc82b8234dc4d84dc4d8a661d878f78f1d81d878f78f1d878f83382378f78f0d82dc78f78f1d81d878f69cb8fb8fe3a000b8fb8f00069ce3a69ce3a0000000000000004d88664d88667977974dcba71d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1200] from ⟨nodeBound1200, True.intro⟩) (verified_append group1199_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1198_1States : List Position := (readCodes 22 0x454a73673973473963563953553153772a72972572172952552751651551451750).map (stepNumber 0xffffffffcccccccc nodeState1198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1198_1 : verifiedNodes 0xffffffffcccccccc target 7 group1198_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074], .cut 4 [3074], .cut 34 [2112], .cut 4 [3074], .cut 34 [2112], .cut 184 [3074], .cut 77 [1026], .cut 77 [1026], .cut 80 [3074], .cut 77 [1026], .cut 41 [3074], .cut 41 [3074], .cut 27 [2115], .cut 27 [2115], .cut 58 [], .cut 27 [1091], .cut 27 [1091], .cut 26 [3075], .cut 27 [1091], .cut 26 [3075], .cut 26 [3075], .cut 1 [3074]] (by decide +kernel)

def nodeState1201 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

end Rowsffffffffcccccccch11

end SixInput128114
