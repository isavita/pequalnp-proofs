import RowSlice0385

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group776_3States : List Position := (readCodes 14 0xc32f61761e61a61d61961561f60b60760d50950550).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_3 : verifiedNodes 0xffffffffcccccccc target 8 group776_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [], .cut 16 [4], .cut 16 [4], .cut 72 [], .cut 1 [3077], .cut 72 [], .cut 36 [3232], .cut 36 [3232], .cut 36 [3232], .cut 35 [], .cut 35 [], .cut 72 [], .cut 72 [], .cut 3 [5]] (by decide +kernel)

def nodeState884 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group884_0States : List Position := (readCodes 9 0xa40640240940540140840440040).map (stepNumber 0xffffffffcccccccc nodeState884)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group884_0 : verifiedNodes 0xffffffffcccccccc target 7 group884_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5], .cut 34 [5], .cut 43 [5], .cut 34 [1124], .cut 43 [5], .cut 34 [1124], .cut 34 [], .cut 34 [5], .cut 34 [1124]] (by decide +kernel)

def nodeState885 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589751908488, 1145324612, 72057589756382412, 3)

def nodeState886 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def nodeState887 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 3689348813882969292, 52428, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound887 : excluded 0xffffffffcccccccc target 5 nodeState887 :=
  joinSelected (ps := []) (codes := (readCodes 60 0x1d878f78f1d84d80870874d809708708748792669c1c71c71d878f1d878f4d80874d808749c79779769c7877871d878f08708f0872877974dcba779769cf0ff0ffa078ff0f78f8230874e4087e0ff0f4e4907907f07f07797f0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def nodeState888 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound888 : excluded 0xffffffffcccccccc target 5 nodeState888 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x918823918fa04d80870874d88230870879239189171c71c78239179174a38170874d8087918797797b18f97797797a2308708f0872877974dc917797f8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound886 : excluded 0xffffffffcccccccc target 6 nodeState886 :=
  joinSelected (ps := ([nodeState887] ++ ([nodeState888] ++ []))) (codes := (readCodes 75 0x82469c82369c4d80870874d808786682308792669c1c71c7823a7a823e2b4d80874d808749c79779769c79782b82379708708f0872877974dcba779769c92669cfa00000874e40878666bb4e44a34a3797f97797ba71d878f78f1d800008709708748778f1d81d878f7877871d878ff8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState887] from ⟨nodeBound887, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState888] from ⟨nodeBound888, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group885_0States : List Position := (readCodes 5 0x730630530430610).map (stepNumber 0xffffffffcccccccc nodeState885)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group885_0 : verifiedNodes 0xffffffffcccccccc target 6 group885_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [5, 1157, 3073], .cut 0 [2053], .cut 11 [1157], .cut 0 [5], .cut 11 [3205]] (by decide +kernel)

def nodeState889 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound889 : excluded 0xffffffffcccccccc target 6 nodeState889 :=
  joinSelected (ps := []) (codes := (readCodes 65 0x69c82369c8634d80870874d882308708792392669c1c71c7823e3b823e3b4d80874d808749c79779769c823797797a2308708f0872877974dcba77971d878f78f1d882378f78fc2308709708748778f1d81d878f7877871d878f69c926d18d180e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group885_1States : List Position := (readCodes 13 0x732632532432a51951a41941731631531431950).map (stepNumber 0xffffffffcccccccc nodeState885)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group885_1 : verifiedNodes 0xffffffffcccccccc target 6 group885_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1124, 3073], .cut 75 [5, 3232], .cut 8 [1124], .cut 34 [5], .cut 8 [3172], .cut 13 [5, 1157, 3073], .cut 6 [5, 1157, 3073], .cut 48 [5, 1157, 3073], .cut 19 [5, 1157, 3073], .cut 8 [], .cut 138 [5, 3232], .cut 8 [], .cut 4 []] (by decide +kernel)

def nodeState890 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def nodeState891 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00888888, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound891 : excluded 0xffffffffcccccccc target 5 nodeState891 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x49c7977977a008708f0877978237974dc7977877871d878f797f17797823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound890 : excluded 0xffffffffcccccccc target 6 nodeState890 :=
  joinSelected (ps := ([nodeState891] ++ [])) (codes := (readCodes 45 0x82449c82349c49c7977977a07970008237974d80870874d808786682308708f4dc49c1c71c74dcc7a8234dcba77974dc7974d80874d80877877871d878f797f97797ba7)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState891] from ⟨nodeBound891, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group885_2States : List Position := (readCodes 17 0xb63a63963863b53a53953853b43a43943843b62862a52952a42).map (stepNumber 0xffffffffcccccccc nodeState885)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group885_2 : verifiedNodes 0xffffffffcccccccc target 6 group885_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1157, 3073], .cut 1 [5, 1157, 3073], .cut 40 [5, 1157, 3073], .cut 41 [5, 1157, 3073], .cut 42 [5], .cut 177 [3141], .cut 206 [2117], .cut 206 [1093], .cut 177 [69], .cut 1 [], .cut 1 [5, 1157, 3073], .cut 16 [4, 1124, 3073], .cut 1 [], .cut 7 [3077], .cut 56 [1028], .cut 56 [2052], .cut 7 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound885 : excluded 0xffffffffcccccccc target 7 nodeState885 :=
  joinSelected (ps := ([nodeState886] ++ (group885_0States ++ ([nodeState889] ++ (group885_1States ++ ([nodeState890] ++ (group885_2States ++ []))))))) (codes := (readCodes 243 0x86492682482369c69c82392682386469c69c4d869c4d80877a008708769c0874d87a04d808782308786692786686682382308792708700092692600069c69c0009261c700069c1c7000823823000e3be3b000823823000e3be3b0004d84d80000870870004d84d800008708700092649c79769c79779792679700069c69c797823797000a2b82b000823823797a2b79779708708700028f08f00008708779728f287797000797ba70004dcba7000ba77970007971d89261d878f69c78f78f92678f1d869c1d878f82378f000c3383300082382378fc3378f78f08708700049709700008708778f49748778f00078f1d80001d81d80001d878f00078f78fba77871d87977871d8ba71d878f79778f0e469c69c6bb9269266bb69c69c0e4926fa00000001e61e80870870e48660e40e40870871e88661e46bb0006bb0e40000e40e4000b8f6bb000b8f2ec7977970e4ba7f970e47977972ecba72e44f478f78f0e4000f8f0e478f78f4f40004e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState886] from ⟨nodeBound886, True.intro⟩) (verified_append group885_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState889] from ⟨nodeBound889, True.intro⟩) (verified_append group885_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState890] from ⟨nodeBound890, True.intro⟩) (verified_append group885_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def group884_1States : List Position := (readCodes 22 0xb43743a72972a62962a52952b42742b32632b41741341641541841441041b40740).map (stepNumber 0xffffffffcccccccc nodeState884)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group884_1 : verifiedNodes 0xffffffffcccccccc target 7 group884_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1124], .cut 43 [5], .cut 0 [5], .cut 0 [5], .cut 43 [5], .cut 7 [5], .cut 0 [5], .cut 7 [5], .cut 7 [5], .cut 43 [5], .cut 3 [5, 1157], .cut 3 [5, 1157], .cut 1 [5, 3205], .cut 3 [5, 1157], .cut 13 [5, 1157], .cut 6 [5, 1157], .cut 48 [5, 1157], .cut 19 [5, 1157], .cut 45 [2053], .cut 15 [5, 1157], .cut 1 [5, 2181], .cut 3 [5, 1157]] (by decide +kernel)

def nodeState892 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

end Rowsffffffffcccccccch11

end SixInput128114
