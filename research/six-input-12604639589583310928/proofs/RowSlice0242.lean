import RowSlice0241

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group35_0 : verifiedNodes 0xffffffffcccccccc target 5 group35_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 39 [1124, 1125], .cut 9 [2179, 166, 1152], .cut 4 [2115, 166, 1152], .cut 3 [2115, 1157]] (by decide +kernel)

def nodeState36 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xccc0ccc0ccccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x5555555544444444], 922126094231719116, 1152657617735961804, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound36 : excluded 0xffffffffcccccccc target 5 nodeState36 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c77a01c77a01d88231d89270878230879277977970dc87a9179170a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound35 : excluded 0xffffffffcccccccc target 6 nodeState35 :=
  joinSelected (ps := (group35_0States ++ ([nodeState36] ++ []))) (codes := (readCodes 55 0x8241c78231c71c77a01c77a0823000823b271c77a01c71d71d89278231d800069c0870870c70879278230870000971c709c1c70dc0dc87a8230dc7977970dc0001d80dc1d80000870dc087687b97b970a3ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group35_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState36] from ⟨nodeBound36, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group32_2States : List Position := (readCodes 17 0x962b42642842442042b32632832432b61861a51951a41641241).map (stepNumber 0xffffffffcccccccc nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_2 : verifiedNodes 0xffffffffcccccccc target 6 group32_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2115, 1157], .cut 3 [2115, 1157], .cut 8 [1124, 166, 1152], .cut 1 [1124, 166, 1152], .cut 40 [1124, 166, 1152], .cut 41 [1124, 166, 1152], .cut 42 [133, 1120], .cut 43 [3236, 1120], .cut 6 [67, 166, 1152], .cut 13 [1124, 3174], .cut 6 [3139, 166, 1152], .cut 21 [133], .cut 43 [3236, 1120], .cut 44 [1092], .cut 13 [3141, 1157], .cut 6 [3139, 166, 1152], .cut 45 [133, 1120]] (by decide +kernel)

def nodeState37 : Position := ([0xcccccccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group37_0States : List Position := (readCodes 2 0x331121).map (stepNumber 0xffffffffcccccccc nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_0 : verifiedNodes 0xffffffffcccccccc target 5 group37_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1120], .cut 46 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound37 : excluded 0xffffffffcccccccc target 6 nodeState37 :=
  joinSelected (ps := (group37_0States ++ [])) (codes := (readCodes 42 0x86429c82329c1d878f78f1d878f92782378f29c0870877a00879278230870971c72dc8238642dc1d878f1d878f0000872dc0870dc7970007972dc0e42dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group37_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group32_3States : List Position := (readCodes 5 0x863a53953b43743).map (stepNumber 0xffffffffcccccccc nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_3 : verifiedNodes 0xffffffffcccccccc target 6 group32_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1157], .cut 6 [133, 1157, 1153], .cut 24 [1124, 166, 1152], .cut 25 [1124, 166, 1152], .cut 26 [1124, 166, 1152]] (by decide +kernel)

def nodeState38 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def nodeState39 : Position := ([0x8c8c8c8c, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState40 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound40 : excluded 0xffffffffcccccccc target 4 nodeState40 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x9180870870c7098b8fb8f0d808709708790791829c9182dc0872dc08768f78f78fb8f7bb918b97b97b1808708f087287b87b870d8b8f797)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 3 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound39 : excluded 0xffffffffcccccccc target 5 nodeState39 :=
  joinSelected (ps := ([nodeState40] ++ [])) (codes := (readCodes 54 0x824807807847098b8fb8f0d880781780790729c29c9262dc807a7a807e0f78f78fb8f7bb926b97b9769c80780f807a07b87b870d8b8f79769c0870870c7000097087087b8f2dc08708768f08f087087287)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 4 [nodeState40] from ⟨nodeBound40, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group38_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffcccccccc nodeState38)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group38_0 : verifiedNodes 0xffffffffcccccccc target 5 group38_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound38 : excluded 0xffffffffcccccccc target 6 nodeState38 :=
  joinSelected (ps := ([nodeState39] ++ (group38_0States ++ []))) (codes := (readCodes 33 0xc782469c82369c82308792708709809869c0d80870000870970d88668230d808768f0872dc08728708708f0870000870a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState39] from ⟨nodeBound39, True.intro⟩) (verified_append group38_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group32_4States : List Position := (readCodes 4 0xa64964a54954).map (stepNumber 0xffffffffcccccccc nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_4 : verifiedNodes 0xffffffffcccccccc target 6 group32_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [1124, 166, 1152], .cut 25 [1124, 166, 1152], .cut 27 [1124], .cut 27 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0xffffffffcccccccc target 7 nodeState32 :=
  joinSelected (ps := (group32_0States ++ ([nodeState33] ++ (group32_1States ++ ([nodeState35] ++ (group32_2States ++ ([nodeState37] ++ (group32_3States ++ ([nodeState38] ++ (group32_4States ++ [])))))))))) (codes := (readCodes 174 0x8649268248231c71c78239268238641c71c71d81c71c70007a07a00001c71c71d87a01d71d88231d80009279270008238231d89271d800069c69c0871c708708769c0870001c70c70878230870009279270008238230879270870000000972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ae3ba7aa7a8238232dce3b2dc0001d878f2dc00078f2dc1d81d80000000000000870872dc0002dc2dc08708700000068f0001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba71d81d80000000000001d81d8ba70003d8ba708708700028f08f000087087ba728f2870000007976bb2dc2dc0a3a7a0a30a32dc2dc6bba7a6ab)) (by decide) (by decide) (by decide +kernel) (verified_append group32_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState33] from ⟨nodeBound33, True.intro⟩) (verified_append group32_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState35] from ⟨nodeBound35, True.intro⟩) (verified_append group32_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState37] from ⟨nodeBound37, True.intro⟩) (verified_append group32_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState38] from ⟨nodeBound38, True.intro⟩) (verified_append group32_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group2_4States : List Position := (readCodes 25 0xd51c51f41b41741e41641d41541c41841441041f31b31e31631d31c31831431f21e21a21d21).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_4 : verifiedNodes 0xffffffffcccccccc target 7 group2_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1092], .cut 3 [133, 1120], .cut 3 [133, 1120], .cut 3 [133, 1120], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 2 [1092], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 6 [133], .cut 6 [133], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 1 [1092], .cut 2 [1092], .cut 6 [3205], .cut 2 [1092], .cut 1 [3140], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 48 [133, 1120], .cut 48 [133, 1120]] (by decide +kernel)

def group2_5States : List Position := (readCodes 3 0xc61f51e51).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_5 : verifiedNodes 0xffffffffcccccccc target 7 group2_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [133, 1120], .cut 48 [133, 1120], .cut 33 [133, 1120]] (by decide +kernel)

def nodeState41 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group41_0States : List Position := (readCodes 3 0x561731531).map (stepNumber 0xffffffffcccccccc nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_0 : verifiedNodes 0xffffffffcccccccc target 6 group41_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1091, 1061], .cut 4 [3139, 1061], .cut 45 [133, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
