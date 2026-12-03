import RowSlice0308

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group401_2States : List Position := (readCodes 7 0x930c30830f20b20e20a20).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_2 : verifiedNodes 0xffffffffcccccccc target 8 group401_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [69], .cut 6 [3205], .cut 70 [], .cut 8 [], .cut 8 [2117], .cut 68 []] (by decide +kernel)

def nodeState444 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 71777217512521932, 3233857728, 71777214291247308, 1)

def group444_0States : List Position := (readCodes 9 0x950550b40740340b30a30630230).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_0 : verifiedNodes 0xffffffffcccccccc target 7 group444_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [], .cut 68 [2117], .cut 80 [2116], .cut 162 [2117], .cut 8 [], .cut 8 [2117], .cut 162 [2117], .cut 65 [1122], .cut 65 [1122]] (by decide +kernel)

def nodeState445 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group445_0States : List Position := (readCodes 10 0x750550740540730630530430620420).map (stepNumber 0xffffffffcccccccc nodeState445)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group445_0 : verifiedNodes 0xffffffffcccccccc target 6 group445_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1152, 1121], .cut 68 [2117, 1088], .cut 8 [2117, 1088], .cut 1 [1125, 2150, 1120], .cut 12 [1061], .cut 1 [3173, 2150, 1120], .cut 65 [1122, 1091], .cut 12 [1125, 1094], .cut 1 [2117, 1152, 1127], .cut 1 [2117, 1152]] (by decide +kernel)

def nodeState446 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group446_0States : List Position := (readCodes 1 0x32).map (stepNumber 0xffffffffcccccccc nodeState446)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group446_0 : verifiedNodes 0xffffffffcccccccc target 5 group446_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1152, 1121]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound446 : excluded 0xffffffffcccccccc target 6 nodeState446 :=
  joinSelected (ps := (group446_0States ++ [])) (codes := (readCodes 61 0x1c769c1c769c69c1c769c1c78238660870871c77971c7798823797797e3b797fbb8667971c769c1c769c82382b823a23ba3ba3866a667974dc7970001c769c1c71d78231d81d8c231d88768661d8787ba71d81d8bb77979079076bb)) (by decide) (by decide) (by decide +kernel) (verified_append group446_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group445_1States : List Position := (readCodes 12 0x862b52852a42942b32732731631531431721).map (stepNumber 0xffffffffcccccccc nodeState445)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group445_1 : verifiedNodes 0xffffffffcccccccc target 6 group445_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1152, 1121], .cut 4 [2117, 1088], .cut 147 [2117, 1088], .cut 4 [2117, 1088], .cut 82 [2117, 3136], .cut 8 [2117, 1088], .cut 68 [2117, 1088], .cut 68 [2117, 1088], .cut 8 [2117, 1152, 1121], .cut 81 [2117, 1152, 1121], .cut 68 [2117, 1088], .cut 41 [2117, 1152, 1121]] (by decide +kernel)

def nodeState447 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group447_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState447)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group447_0 : verifiedNodes 0xffffffffcccccccc target 5 group447_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound447 : excluded 0xffffffffcccccccc target 6 nodeState447 :=
  joinSelected (ps := (group447_0States ++ [])) (codes := (readCodes 45 0x1cf1c78231c7863797a2b7978238261c7bab1c7866797bab7978238660870871c749c1c74dc7970007974dc4dca2b8234dc8664dc4dca661d878f78778790790f797907)) (by decide) (by decide) (by decide +kernel) (verified_append group447_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group445_2States : List Position := (readCodes 12 0xb63a63963863b53a53953853b43a43943843).map (stepNumber 0xffffffffcccccccc nodeState445)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group445_2 : verifiedNodes 0xffffffffcccccccc target 6 group445_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [67, 2150, 1120], .cut 9 [2117, 1088], .cut 8 [2117, 1088], .cut 1 [3139, 2150, 1120], .cut 1 [2117, 1088], .cut 1 [2117, 1088, 1185], .cut 8 [2117, 1088], .cut 1 [2117, 1088], .cut 17 [1058], .cut 46 [2117, 1088], .cut 104 [2117, 1088], .cut 68 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound445 : excluded 0xffffffffcccccccc target 7 nodeState445 :=
  joinSelected (ps := (group445_0States ++ ([nodeState446] ++ (group445_1States ++ ([nodeState447] ++ (group445_2States ++ [])))))) (codes := (readCodes 243 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab9270870001c71c700069c69c0001c71c700069c69c000823823000a2ba2b000823823000a2ba2b000866866000babbab000866866000babbab0001c71c77973cf3c77971c71c70003cf1cf000823823797a2b797797823797000a2ba2b797866797000babbab000866866797bab7970000004dc1d81c71c778f69c78f78f1c71c71d869c1d72dc8232dc78fc3378f78f82378f2dcc332dc78f86678f2dcc762dc2dc8662dc78fc7678f2dc0002dc78f00078f78f00078f2dc0002dc78f0007871d87977871d80001d878f79778f0e41c71c79079269079071c71c70e4926d180a30000a39078239079070009070a38230a39070009070a38660a30a30008079078668072ab000b0f9070009079070009072ab0002ab2ab7977979070009079077979072ab00090fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group445_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState446] from ⟨nodeBound446, True.intro⟩) (verified_append group445_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState447] from ⟨nodeBound447, True.intro⟩) (verified_append group445_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState448 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group448_0States : List Position := (readCodes 2 0x161360).map (stepNumber 0xffffffffcccccccc nodeState448)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group448_0 : verifiedNodes 0xffffffffcccccccc target 6 group448_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1152], .cut 1 [2117, 1152, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound448 : excluded 0xffffffffcccccccc target 7 nodeState448 :=
  joinSelected (ps := (group448_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c78238668239231c769c1c769c823a2b823a2b866bab866bab1c73c71c71cf823797797a2b797bab8667974dc1c778f1c71d72dc78f78f2dc78f2dc2dc78f2dc78f78f2dc7877871d878f1c70a31c70e30a38230000a70a38662ab0a30a32ab7970a37972ab78f0a378f4a31c769c1c769c000)) (by decide) (by decide) (by decide +kernel) (verified_append group448_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group444_1States : List Position := (readCodes 2 0x870960).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_1 : verifiedNodes 0xffffffffcccccccc target 7 group444_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1120], .cut 142 []] (by decide +kernel)

def nodeState449 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group449_0States : List Position := (readCodes 8 0x373273173073263063372072).map (stepNumber 0xffffffffcccccccc nodeState449)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group449_0 : verifiedNodes 0xffffffffcccccccc target 6 group449_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2117, 1152], .cut 68 [], .cut 58 [2117], .cut 27 [3], .cut 41 [2117], .cut 56 [2117, 1056], .cut 8 [2051], .cut 169 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound449 : excluded 0xffffffffcccccccc target 7 nodeState449 :=
  joinSelected (ps := (group449_0States ++ [])) (codes := (readCodes 103 0x69c8648238238648641c78231c78660870874d84980870871c70878668230870000000000001c70001c7000823a2b823a2b087bab08728f0007977970001c73c71c71cf797a2b82379708708f0877974dc2dc78f78f2dc1c778f1c71d778f83382378f0870970874872dc78f78f2dc7877871d878f0e40a30a30e41c70a31c70e49070870a3087866b8fb8f0a32ab7970a37972ab78f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group449_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group444_2States : List Position := (readCodes 12 0xb51751551851741641541441631431b70a70).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_2 : verifiedNodes 0xffffffffcccccccc target 7 group444_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1152], .cut 17 [1122], .cut 8 [2117, 1152], .cut 68 [2117], .cut 8 [2117], .cut 1 [2117, 1158], .cut 12 [], .cut 1 [2117, 3206], .cut 12 [1125], .cut 65 [1122], .cut 12 [1125], .cut 12 [1125]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
