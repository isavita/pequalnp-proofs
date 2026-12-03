import RowSlice0359

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_6 : verifiedNodes 0xffffffffcccccccc target 7 group719_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound719 : excluded 0xffffffffcccccccc target 8 nodeState719 :=
  joinSelected (ps := (group719_0States ++ ([nodeState720] ++ (group719_1States ++ ([nodeState722] ++ (group719_2States ++ ([nodeState723] ++ (group719_3States ++ ([nodeState727] ++ (group719_4States ++ ([nodeState728] ++ (group719_5States ++ (group719_6States ++ []))))))))))))) (codes := (readCodes 232 0x9260008641c71c70008230008230008231c71c70008640008640008640008640008230008230008230008230008640008640004d869c4980000871c708700008769c0870004d81c70c7000087000087000bab000bab000bab000bab000087000087000bab823823000087927087000087823087000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797000797000ba7000ba7000ba7000ba7000797000797000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f00078f00000000000000000000000000078f00078f00000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f000000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group719_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState720] from ⟨nodeBound720, True.intro⟩) (verified_append group719_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState722] from ⟨nodeBound722, True.intro⟩) (verified_append group719_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState723] from ⟨nodeBound723, True.intro⟩) (verified_append group719_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState727] from ⟨nodeBound727, True.intro⟩) (verified_append group719_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState728] from ⟨nodeBound728, True.intro⟩) (verified_append group719_5 (verified_append group719_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

def group689_2States : List Position := (readCodes 1 0xc21).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_2 : verifiedNodes 0xffffffffcccccccc target 8 group689_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1061]] (by decide +kernel)

def nodeState730 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group730_0States : List Position := (readCodes 25 0xf41e41a41d41941c41f31b31731f21b21e21621f30b30730330e30630d30530c30830430030).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_0 : verifiedNodes 0xffffffffcccccccc target 7 group730_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1061], .cut 0 [1061], .cut 43 [1061], .cut 43 [1061], .cut 7 [1061], .cut 7 [2148, 1094], .cut 0 [1061], .cut 0 [1124, 1094], .cut 7 [1061], .cut 7 [1061], .cut 43 [1061], .cut 43 [1061], .cut 3 [1124, 1094], .cut 3 [1124, 1094], .cut 3 [1124, 1094], .cut 3 [1124, 1094], .cut 1 [3172, 1094], .cut 3 [1124, 1094], .cut 3 [1124, 1094], .cut 6 [1124, 1094], .cut 13 [1124, 1094], .cut 13 [1124, 1094], .cut 6 [1124, 1094], .cut 6 [1124, 1094], .cut 6 [1124, 1094]] (by decide +kernel)

def group730_1States : List Position := (readCodes 16 0xc42f32b32732f61e61a61d61961c61f51b51e51d51c51851).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_1 : verifiedNodes 0xffffffffcccccccc target 7 group730_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1124], .cut 29 [1124], .cut 7 [2148, 1094], .cut 2 [1124, 1094], .cut 43 [1061], .cut 43 [1061], .cut 33 [1124, 1094], .cut 45 [1061], .cut 45 [1061], .cut 15 [1124, 1094], .cut 15 [1124, 1094], .cut 34 [1124, 1094], .cut 1 [2148, 1094], .cut 3 [1124, 1094], .cut 3 [1124, 1094], .cut 50 [1124, 1094]] (by decide +kernel)

def nodeState731 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group731_0States : List Position := (readCodes 25 0x954454b53853b43743a62962b52852b42642842442042b32632832432b41641841441740540).map (stepNumber 0xffffffffcccccccc nodeState731)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group731_0 : verifiedNodes 0xffffffffcccccccc target 6 group731_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 1094], .cut 9 [2179, 1094], .cut 3 [68, 1157, 1127], .cut 4 [1091, 1094], .cut 3 [2116, 1157, 1127], .cut 43 [1091, 1094], .cut 43 [1091, 1094], .cut 6 [67, 1124, 1127], .cut 43 [1091, 1094], .cut 6 [3139, 1124, 1127], .cut 6 [1061], .cut 6 [1124, 1094], .cut 6 [1091, 1094], .cut 3 [2116, 1157, 1127], .cut 6 [3139, 1124, 1127], .cut 29 [1124, 1124], .cut 43 [1091, 1094], .cut 45 [1091, 1094], .cut 77 [1061], .cut 1 [2115, 1157, 1127], .cut 8 [1124, 1094], .cut 29 [1124, 1124], .cut 29 [1124, 1124], .cut 55 [1124, 1094], .cut 9 [2179, 1094]] (by decide +kernel)

def group731_1States : List Position := (readCodes 5 0xb64864a54654254).map (stepNumber 0xffffffffcccccccc nodeState731)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group731_1 : verifiedNodes 0xffffffffcccccccc target 6 group731_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 1094], .cut 29 [1124, 1124], .cut 9 [2179, 1094], .cut 79 [1124, 1094], .cut 42 [1061, 2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound731 : excluded 0xffffffffcccccccc target 7 nodeState731 :=
  joinSelected (ps := (group731_0States ++ (group731_1States ++ []))) (codes := (readCodes 135 0x8641c71c7823bb08238231c71c7864bb08630001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000000000000823823ba7000b274d869c4980871c708708769c0874d81c70c700082382308792708708782308700092792300000008f4dc1c71c700069c49c0001c71c74dc69c4dc0008238234dce3b4dc4dc8234dc000e3be33000ba77974dc0007974dcba74dc0000000000000870874dc0004dc4dc087087000000697000ba7ba71d80001d81d8ba71d80000003d8b0f000b07907ba7907907000907b0fba790f)) (by decide) (by decide) (by decide +kernel) (verified_append group731_0 (verified_append group731_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group730_2States : List Position := (readCodes 25 0x853f43b43e43a43d43943c43843f62b62e62d62c62862f52e52a52d52952c52f42e42a42d42).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_2 : verifiedNodes 0xffffffffcccccccc target 7 group730_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [1060], .cut 8 [1124, 1094], .cut 8 [1124, 1094], .cut 75 [1061], .cut 81 [1124, 1094], .cut 9 [2179, 1094], .cut 9 [2179, 1094], .cut 8 [1124, 1094], .cut 8 [1124, 1094], .cut 80 [1060], .cut 41 [1124, 1094], .cut 41 [1124, 1094], .cut 83 [1061], .cut 56 [1124, 1094], .cut 42 [1061], .cut 80 [1060], .cut 6 [67, 1094], .cut 43 [1061], .cut 13 [1061], .cut 13 [1124, 1094], .cut 13 [1061], .cut 43 [1061], .cut 6 [3139, 1094], .cut 43 [1061], .cut 29 [1124]] (by decide +kernel)

def group730_3States : List Position := (readCodes 11 0xd63963c63863f53b53e53a53d53953c53).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_3 : verifiedNodes 0xffffffffcccccccc target 7 group730_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [1061], .cut 7 [1061], .cut 7 [2148, 1094], .cut 7 [1061], .cut 43 [1061], .cut 43 [1061], .cut 43 [1061], .cut 34 [1061], .cut 43 [1061], .cut 45 [1061], .cut 45 [1061]] (by decide +kernel)

def nodeState732 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group732_0States : List Position := (readCodes 25 0x962562b52a52952852b42a42942842b32732a32932532132832721621521421720620520420).map (stepNumber 0xffffffffcccccccc nodeState732)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group732_0 : verifiedNodes 0xffffffffcccccccc target 6 group732_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2053, 1094], .cut 36 [1061], .cut 0 [5, 1094], .cut 36 [1061], .cut 1 [2052, 1094], .cut 41 [1124, 1094], .cut 1 [4, 1094], .cut 3 [2051, 1094], .cut 1 [2051, 1094], .cut 15 [1061], .cut 15 [2051, 1094], .cut 15 [1061], .cut 3 [2052, 1094], .cut 41 [1124, 2080, 1127], .cut 1 [3, 1094], .cut 46 [1061], .cut 27 [1061], .cut 27 [1061], .cut 46 [1061], .cut 29 [1124, 2080], .cut 36 [1061], .cut 36 [1061], .cut 29 [1124, 2080], .cut 45 [1061], .cut 56 [1061, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound732 : excluded 0xffffffffcccccccc target 7 nodeState732 :=
  joinSelected (ps := (group732_0States ++ [])) (codes := (readCodes 99 0x86469c69c823fc082382369c69c864fc08644d869c4d80877a008708769c0874d87a04d8bab823823087927087087823087bab9279230000001c70008648640008238230008648640008238230004d84d80000870870004d84d80000870870000004dc00079779700000000000079779778f00078f1d80001d81d80001d878f00078f9070009071e60001e61e60001e6907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group732_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
