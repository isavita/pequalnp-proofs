import RowSlice0300

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound393 : excluded 0xffffffffcccccccc target 8 nodeState393 :=
  joinSelected (ps := (group393_0States ++ (group393_1States ++ ([nodeState394] ++ (group393_2States ++ ([nodeState395] ++ (group393_3States ++ []))))))) (codes := (readCodes 135 0x3cfa6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c70000000000000000000000000000000000000001c71c70009269260001c71c70009269260008238230009279270008238230009279270000000000870000870870000870000000004d80004980871c70870870000874d81c70c70878230870009279270008238230879270870000008660000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec0a30000a30a30000a32ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group393_0 (verified_append group393_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState394] from ⟨nodeBound394, True.intro⟩) (verified_append group393_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState395] from ⟨nodeBound395, True.intro⟩) (verified_append group393_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group351_6States : List Position := (readCodes 23 0xf54b54e54a54d54954c54854f63e63d63c63f53e53a53d53953c53f43b43743f62e62).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_6 : verifiedNodes 0xffffffffcccccccc target 8 group351_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1093], .cut 135 [], .cut 1 [2117], .cut 65 [], .cut 65 [], .cut 24 [1093], .cut 24 [1093], .cut 24 [1093], .cut 25 [1093], .cut 25 [1093], .cut 24 [1093], .cut 26 [1093], .cut 27 [1093], .cut 17 [], .cut 17 [], .cut 1 [65], .cut 24 [1093], .cut 24 [1093], .cut 24 [1093], .cut 25 [1093], .cut 25 [1093], .cut 1 [2113], .cut 24 [1093]] (by decide +kernel)

def nodeState396 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group396_0States : List Position := (readCodes 11 0x531c31431f30730e30630d30530c30430).map (stepNumber 0xffffffffcccccccc nodeState396)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group396_0 : verifiedNodes 0xffffffffcccccccc target 7 group396_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5], .cut 26 [5], .cut 36 [1093], .cut 26 [5], .cut 1 [2053], .cut 155 [], .cut 36 [3141], .cut 26 [5], .cut 2 [4], .cut 33 [1093, 32], .cut 7 [2052]] (by decide +kernel)

def nodeState397 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0x505ffff4444cccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 361976816900295884, 281470681795788, 361700865251492932, 1)

def group397_0States : List Position := (readCodes 2 0x343331).map (stepNumber 0xffffffffcccccccc nodeState397)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group397_0 : verifiedNodes 0xffffffffcccccccc target 6 group397_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [4, 2085], .cut 2 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound397 : excluded 0xffffffffcccccccc target 7 nodeState397 :=
  joinSelected (ps := (group397_0States ++ [])) (codes := (readCodes 73 0x8648238238644d80870874d8087866823087926d36926d36823c74823c740874d80874d81c78238648238640874d80874d80004dc7977974dc79782b82379708708f0872874dc7977974dc4dc7977974dc92678f78fd3678f83382378f0870970874871d800078f4f40a30a34f4)) (by decide) (by decide) (by decide +kernel) (verified_append group397_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group396_1States : List Position := (readCodes 1 0x631).map (stepNumber 0xffffffffcccccccc nodeState396)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group396_1 : verifiedNodes 0xffffffffcccccccc target 7 group396_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2052]] (by decide +kernel)

def nodeState398 : Position := ([0xcccccccc, 0xfafa00008888, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 275951648802952, 281470681795788, 361700865251492932, 2)

def group398_0States : List Position := (readCodes 2 0x342141).map (stepNumber 0xffffffffcccccccc nodeState398)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group398_0 : verifiedNodes 0xffffffffcccccccc target 6 group398_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2052], .cut 34 [1093, 32, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound398 : excluded 0xffffffffcccccccc target 7 nodeState398 :=
  joinSelected (ps := (group398_0States ++ [])) (codes := (readCodes 72 0x8648238238644d80870874d808786682308769c8238648238640874d80874d84dc7977974dc79782b82379708708f0872874dc7977974dc92678f78fd3678f83382378f087097087487000926d36926d36864823864823866087866087000ba7797ba77971d80a30e40e40a3)) (by decide) (by decide) (by decide +kernel) (verified_append group398_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group396_2States : List Position := (readCodes 5 0x532c32432f31731).map (stepNumber 0xffffffffcccccccc nodeState396)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group396_2 : verifiedNodes 0xffffffffcccccccc target 7 group396_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [4], .cut 34 [1093, 32], .cut 8 [3], .cut 41 [1093, 32], .cut 9 [2051]] (by decide +kernel)

def nodeState399 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0x5ff05ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 432070683179893964, 71777214291247308, 361700865251492932, 1)

def group399_0States : List Position := (readCodes 2 0x343332).map (stepNumber 0xffffffffcccccccc nodeState399)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group399_0 : verifiedNodes 0xffffffffcccccccc target 6 group399_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3, 2084], .cut 8 [2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound399 : excluded 0xffffffffcccccccc target 7 nodeState399 :=
  joinSelected (ps := (group399_0States ++ [])) (codes := (readCodes 57 0x8648238238644d80870874d8087866823087926b2e926b2e823a6c823a6c087a6e087a6e1c78238648238640874d80874d8000926797797b2e79782b82379708708f0872874dc0007972dc78f78f2dc2ec0a30a32ec)) (by decide) (by decide) (by decide +kernel) (verified_append group399_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group396_3States : List Position := (readCodes 7 0x943c43843f32732e32632).map (stepNumber 0xffffffffcccccccc nodeState396)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group396_3 : verifiedNodes 0xffffffffcccccccc target 7 group396_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2051], .cut 163 [1093, 32], .cut 9 [3], .cut 135 [], .cut 1 [2], .cut 26 [5], .cut 27 [1093]] (by decide +kernel)

def nodeState400 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 361700865251492932, 1085102592520621068, 1)

def group400_0States : List Position := (readCodes 5 0x375175374353243).map (stepNumber 0xffffffffcccccccc nodeState400)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group400_0 : verifiedNodes 0xffffffffcccccccc target 6 group400_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1120], .cut 1 [2050], .cut 26 [5, 1120], .cut 1 [1093, 32, 1092], .cut 36 [1093, 2080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound400 : excluded 0xffffffffcccccccc target 7 nodeState400 :=
  joinSelected (ps := (group400_0States ++ [])) (codes := (readCodes 40 0x8648238238640009260008239278239270000870879260879278230874d869c823864823864000087000ba7797797ba71d878f78f1d81e80a30a31e8)) (by decide) (by decide) (by decide +kernel) (verified_append group400_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group396_4States : List Position := (readCodes 19 0xf65e65d65c65f63b63763f53b53e53a53d53953c53853f43b43e43a43).map (stepNumber 0xffffffffcccccccc nodeState396)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group396_4 : verifiedNodes 0xffffffffcccccccc target 7 group396_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 26 [5], .cut 1 [2050], .cut 26 [5], .cut 64 [], .cut 64 [1093, 32], .cut 16 [1060, 32], .cut 16 [1060, 32], .cut 64 [1093, 32], .cut 64 [1093, 32], .cut 64 [], .cut 64 [1093, 32], .cut 72 [], .cut 36 [1093], .cut 72 [], .cut 64 [1093, 32], .cut 66 [1093, 32], .cut 64 [1093, 32], .cut 64 [1093, 32]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound396 : excluded 0xffffffffcccccccc target 8 nodeState396 :=
  joinSelected (ps := (group396_0States ++ ([nodeState397] ++ (group396_1States ++ ([nodeState398] ++ (group396_2States ++ ([nodeState399] ++ (group396_3States ++ ([nodeState400] ++ (group396_4States ++ [])))))))))) (codes := (readCodes 100 0x864926864000823bb0823000823926823000864bb08640000000001c70000008238230000008648640000008238230000008648640000000870870000004d84d80000000870870000004d84d80004dc0004dc0007970007970007970007970004dc0004dc0001d80001d800078f00078f00078f00078f0001d80001d80000e4000b8f0000a3000b8f0000a30000a30000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group396_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState397] from ⟨nodeBound397, True.intro⟩) (verified_append group396_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState398] from ⟨nodeBound398, True.intro⟩) (verified_append group396_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState399] from ⟨nodeBound399, True.intro⟩) (verified_append group396_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState400] from ⟨nodeBound400, True.intro⟩) (verified_append group396_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
