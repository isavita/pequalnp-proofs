import RowSlice0407

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1006 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group1006_0States : List Position := (readCodes 7 0x240140040330130220020).map (stepNumber 0xffffffffcccccccc nodeState1006)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1006_0 : verifiedNodes 0xffffffffcccccccc target 6 group1006_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133, 1157], .cut 34 [2181, 1157], .cut 69 [], .cut 8 [1124], .cut 0 [3074, 2054], .cut 0 [1124], .cut 0 []] (by decide +kernel)

def nodeState1007 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00404040, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589747171392, 2358021260, 72057589756382412, 3)

def group1007_0States : List Position := (readCodes 1 0x131).map (stepNumber 0xffffffffcccccccc nodeState1007)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1007_0 : verifiedNodes 0xffffffffcccccccc target 5 group1007_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1007 : excluded 0xffffffffcccccccc target 6 nodeState1007 :=
  joinSelected (ps := (group1007_0States ++ [])) (codes := (readCodes 81 0x82469c82369c49849869c4d84d88668234d81c71c792669c823e3b823e3b8664d808708749c49c7987984dc82b8234dc4d84dc4d8a66797797ba74dc1d829c9261d81d88338231d80d80d82dc1d878f78f0001d80dc1d81d83d869cb8fb8ffa0907b8f8664d8b8f6bbb8fb8f0a3b87b874dcb8f1d8b8fb8f6bb)) (by decide) (by decide) (by decide +kernel) (verified_append group1007_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState1008 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def nodeState1009 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def nodeState1010 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1010 : excluded 0xffffffffcccccccc target 4 nodeState1010 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x9180870870c7098b8fb8f0d808709708790791829c9182dc0872dc08768f78f78fb8f7bb918b97b97b1808708f087287b87b870d8b8f797)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 3 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1009 : excluded 0xffffffffcccccccc target 5 nodeState1009 :=
  joinSelected (ps := ([nodeState1010] ++ [])) (codes := (readCodes 54 0x9189171c71c749849869c4d80870874d891791869c91869c917a5c9176ab4d8a5c4d87bb918b97b97b189174ab917b17b97ba34d8b977971d8b8fb8f1d8b8f917907907b8f0d8000b8f78fb87b871d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 4 [nodeState1010] from ⟨nodeBound1010, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group1008_0States : List Position := (readCodes 2 0x330030).map (stepNumber 0xffffffffcccccccc nodeState1008)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1008_0 : verifiedNodes 0xffffffffcccccccc target 5 group1008_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074, 2054, 1120], .cut 7 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1008 : excluded 0xffffffffcccccccc target 6 nodeState1008 :=
  joinSelected (ps := ([nodeState1009] ++ (group1008_0States ++ []))) (codes := (readCodes 77 0x69c8231c71c749849869c4d80870874d892392669c92669c823e3b823e3b4d8fbb4d8fbb92669c92669c82382b823a234d8ba34d8a667971d869c9261d88231d81d8c230d80d88661d878fba71d83d869cb8fb8fd18b8f0a3907907b8f0e64d8b8f000b8fb8f000b87b871e6b8f1d8b8fb8f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1009] from ⟨nodeBound1009, True.intro⟩) (verified_append group1008_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1006 : excluded 0xffffffffcccccccc target 7 nodeState1006 :=
  joinSelected (ps := (group1006_0States ++ ([nodeState1007] ++ ([nodeState1008] ++ [])))) (codes := (readCodes 79 0x82469c82369c49849869c4d84d88668234d892669c92669c823e3b823e3b4d8fbb4d8fbb92669c92669c82382b823a234d8ba34d8a667971d869c9261d81d88338231d80d80d88661d878fba71d83d869cb8fb8f92669c9261c71c70000870874d8866000000000000000ba7000ba71d80001d80000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1006_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1007] from ⟨nodeBound1007, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1008] from ⟨nodeBound1008, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1005_1States : List Position := (readCodes 7 0x661261961561161461760).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_1 : verifiedNodes 0xffffffffcccccccc target 7 group1005_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1124], .cut 6 [4, 1157], .cut 34 [1124], .cut 34 [1124], .cut 223 [2112], .cut 6 [2052, 1157], .cut 6 [2052, 1157]] (by decide +kernel)

def nodeState1011 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 193166154173580, 281470681795788, 5787213826776645696, 2)

def group1011_0States : List Position := (readCodes 4 0x62171161321).map (stepNumber 0xffffffffcccccccc nodeState1011)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1011_0 : verifiedNodes 0xffffffffcccccccc target 6 group1011_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1124, 3107], .cut 26 [1124, 1061], .cut 1 [1124, 3107, 1094], .cut 8 [3074, 2053, 1190]] (by decide +kernel)

def nodeState1012 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1012_0States : List Position := (readCodes 1 0x151).map (stepNumber 0xffffffffcccccccc nodeState1012)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1012_0 : verifiedNodes 0xffffffffcccccccc target 5 group1012_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 224 [1124]] (by decide +kernel)

def nodeState1013 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1013 : excluded 0xffffffffcccccccc target 5 nodeState1013 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x69c7a082369c48786648f4874dc78f7877871d89278231d80a390f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1012 : excluded 0xffffffffcccccccc target 6 nodeState1012 :=
  joinSelected (ps := (group1012_0States ++ ([nodeState1013] ++ []))) (codes := (readCodes 39 0x7a082469c82369c823b270008234984874874c748f48786682348749c78f78f4dc4dc78f78778778fc7a82378f4874dc4876870000a3b8fb87b87)) (by decide) (by decide) (by decide +kernel) (verified_append group1012_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1013] from ⟨nodeBound1013, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group1011_1States : List Position := (readCodes 5 0x373363063243372).map (stepNumber 0xffffffffcccccccc nodeState1011)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1011_1 : verifiedNodes 0xffffffffcccccccc target 6 group1011_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [2112, 2053], .cut 13 [2, 2053], .cut 34 [2112, 2053], .cut 34 [2112, 2053], .cut 34 [2112, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1011 : excluded 0xffffffffcccccccc target 7 nodeState1011 :=
  joinSelected (ps := (group1011_0States ++ ([nodeState1012] ++ (group1011_1States ++ [])))) (codes := (readCodes 72 0x7a082469c82369c82392792782349869c4d84874d88668234d800078f78f69c00078f78f00078fe3b82378f78f0004d878f00069cba769c000ba7ba700082382b823a234d886e4d8a667871d869c0001d80001d89278231d80d80d88661d82dc0001d81d83d8b8f0a31d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1011_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1012] from ⟨nodeBound1012, True.intro⟩) (verified_append group1011_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1005_2States : List Position := (readCodes 8 0x762362662562862462062761).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_2 : verifiedNodes 0xffffffffcccccccc target 7 group1005_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124], .cut 8 [1124], .cut 8 [1124], .cut 8 [1124, 3107], .cut 80 [3074], .cut 8 [1124], .cut 42 [2115], .cut 80 [3074]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
