import RowSlice0244

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound57 : excluded 0xffffffffcccccccc target 4 nodeState57 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x9180870870c7098b8fb8f0d808709708790791829c9182dc0872dc08768f78f78fb8f7bb918b97b97b1808708f087287b87b870d8b8f797)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 3 [] from True.intro)

def group56_0States : List Position := (readCodes 7 0xa40940b30830b20820a10).map (stepNumber 0xffffffffcccccccc nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_0 : verifiedNodes 0xffffffffcccccccc target 4 group56_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 1120, 3140, 2056, 1184], .cut 60 [3074, 2054, 1120], .cut 61 [1093, 2086, 3168], .cut 30 [3141, 2086, 1120], .cut 15 [133, 1120, 3140, 2056, 1184]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound56 : excluded 0xffffffffcccccccc target 5 nodeState56 :=
  joinSelected (ps := ([nodeState57] ++ (group56_0States ++ []))) (codes := (readCodes 120 0xe4d18d18087bb0087087d180870e4bb00c74d869c498b8fd18b8fb8f69cb8f4d8d184d8b8f0870874d8d174974d8087087b8fd179074dcd18d1879769c797797d187974dc69cf187970870874dc28f08f4dc08708779728f2877974d8b874dcb8fb874dc4d84d8797b8fb8f2dc926918000d189180009269262dcd18d180000870872dcd179172dc087087000d17487000b8f78f2dc4d878f2dcb8fb8f0004d84d82dcba70dc000797797000ba7b972dc797797)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 4 [nodeState57] from ⟨nodeBound57, True.intro⟩) (verified_append group56_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)))

def nodeState58 : Position := ([0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound58 : excluded 0xffffffffcccccccc target 5 nodeState58 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x69c807807847498b8fb8f4d8807c1780790749c7977974dc80780f807a07b87b874d8b8f29c29c9262dc807917807c0778f78fb8f4d80dc797b9779769c926d18d18087)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group55_1States : List Position := (readCodes 1 0x940).map (stepNumber 0xffffffffcccccccc nodeState55)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group55_1 : verifiedNodes 0xffffffffcccccccc target 5 group55_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1088, 3139, 2055]] (by decide +kernel)

def nodeState59 : Position := ([0x8c8c8c8c, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound59 : excluded 0xffffffffcccccccc target 5 nodeState59 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x824807807847098b8fb8f0d880781780790729c29c9262dc807a7a807e0f78f78fb8f7bb926b97b9769c80780f807a07b87b870d8b8f7972dc08708768f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group55_2States : List Position := (readCodes 5 0xa51951b31831a21).map (stepNumber 0xffffffffcccccccc nodeState55)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group55_2 : verifiedNodes 0xffffffffcccccccc target 5 group55_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3074, 2054, 199, 1184], .cut 6 [3074, 2054, 199, 1184], .cut 6 [3074, 2054, 199, 1184], .cut 30 [2053, 3174], .cut 15 [3074, 2054, 199, 1184]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound55 : excluded 0xffffffffcccccccc target 6 nodeState55 :=
  joinSelected (ps := (group55_0States ++ ([nodeState56] ++ ([nodeState58] ++ (group55_1States ++ ([nodeState59] ++ (group55_2States ++ []))))))) (codes := (readCodes 171 0x86492682480769c80780792680786469c8474d869c498b8f926b8fb8f69cb8f4d89264d8b8f807807866d17c17866807807b8fd179074dc92649c79769c7977979267974dc69c4dc797807807c7aa0f80fc7a807807797a0fa077974d8b874dcb8fb874dc4d84d8797b8fb8f2dc92629c00069c29c0009269262dc69c2dc2dc807807a7ad17917a7a8078072dcd17c07000b8f78f2dc4d878f2dcb8fb8f0004d84d82dcba70dc000797797000ba7b972dc7977970e469c69c08792608708769c0870e49260c70000000000004d8497087b8f0870874d8087000b8fb8f28f4dc08f0877970870874dc08728f7972874b32dc2dc087a7a0870872dc0874b3a7a487)) (by decide) (by decide) (by decide +kernel) (verified_append group55_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState56] from ⟨nodeBound56, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState58] from ⟨nodeBound58, True.intro⟩) (verified_append group55_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState59] from ⟨nodeBound59, True.intro⟩) (verified_append group55_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))))))

def nodeState60 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState61 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound61 : excluded 0xffffffffcccccccc target 5 nodeState61 :=
  joinSelected (ps := []) (codes := (readCodes 60 0x69c0870870c749849869c4d808749708792349c7977974dc08708f0872877974dc4d879729c29c9262dc0872dc08748778f78f2dc4d80dc797ba779769c926d18d180870a3087807b8fb8f4d8c58797f97797c5c2dc2fa2dca5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound60 : excluded 0xffffffffcccccccc target 6 nodeState60 :=
  joinSelected (ps := ([nodeState61] ++ [])) (codes := (readCodes 62 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879729c29c9262dc2dc8338232dc78f78f2dc4d80dc797ba779769c92669c92669c0870870c700049708708786608f0870872872dc0870874870a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState61] from ⟨nodeBound61, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState62 : Position := ([0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState63 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group63_0States : List Position := (readCodes 3 0x150240140).map (stepNumber 0xffffffffcccccccc nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_0 : verifiedNodes 0xffffffffcccccccc target 4 group63_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [3141, 35, 2055, 1152], .cut 62 [133, 1120, 1127], .cut 30 [3141, 2086, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound63 : excluded 0xffffffffcccccccc target 5 nodeState63 :=
  joinSelected (ps := (group63_0States ++ [])) (codes := (readCodes 57 0xd1869cd17d170e30a3d17087087498b8fb8f4d84d8b8fb8f4d8b8fd1790790749c7977974dc4dc7977974dc7974dcd17797b87b874d8b8f29c29c0002dc2dc0000002dc9179172dcd1778f78fb8f4d80dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group63_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group62_0States : List Position := (readCodes 3 0x161251151).map (stepNumber 0xffffffffcccccccc nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_0 : verifiedNodes 0xffffffffcccccccc target 5 group62_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [2, 2054, 3207], .cut 62 [133, 1120], .cut 30 [2053, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound62 : excluded 0xffffffffcccccccc target 6 nodeState62 :=
  joinSelected (ps := ([nodeState63] ++ (group62_0States ++ []))) (codes := (readCodes 75 0x926824d17d1769c823d17807807498b8fb8f4d84d8b8fb8f4d8b8fd1790790749c7977974dc4dc7977974dc79782bd17797b87b874d8b8f29c29c0002dc2dc0000002dc917917823d1778f78fb8f4d80dc797b9779769c0a369c0e30870004d8b8f4d8b8f4dc7974dc7972dc0a32dc4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState63] from ⟨nodeBound63, True.intro⟩) (verified_append group62_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group54_1States : List Position := (readCodes 9 0xa53653253953453a51651951451).map (stepNumber 0xffffffffcccccccc nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_1 : verifiedNodes 0xffffffffcccccccc target 6 group54_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [4, 166, 1152], .cut 13 [3141, 35], .cut 6 [2052, 166, 1152], .cut 63 [3074], .cut 33 [133, 1120], .cut 27 [], .cut 27 [], .cut 27 [133, 1120], .cut 27 []] (by decide +kernel)

def nodeState64 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050504044444, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040], 361700864173556804, 1085102592520670412, 6148914690950186052, 0)

def group64_0States : List Position := (readCodes 1 0x131).map (stepNumber 0xffffffffcccccccc nodeState64)

end Rowsffffffffcccccccch11

end SixInput128114
