import RowSlice0149

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffaaaacccc8888h9
def group9_2States : List Position := (readCodes 4 0xe32d32c32d51).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_2 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1060], .cut 6 [1060], .cut 13 [1061], .cut 6 [1060]] (by decide +kernel)

def nodeState15 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf000a000c000800, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000], 1080874905886525440, 71776849219027080, 1085097073487644680, 3)

def group15_0States : List Position := (readCodes 2 0x230130).map (stepNumber 0xffffaaaacccc8888 nodeState15)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffffaaaacccc8888 target 6 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 38 0x69cc3369c8644984974974d7864497497d3369c7a069c7a0a6c864a6c864a6ed36797797798864797797a6c4dc1d82dc2dc1d8d17000000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group9_3States : List Position := (readCodes 3 0xe42d42c42).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_3 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1060], .cut 2 [1060], .cut 3 []] (by decide +kernel)

def nodeState16 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33002200cc008800, 0x33332222cccc8888, 0x5555000044440000], 3674974682752256000, 71776849219027080, 3689330052606757000, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xffffaaaacccc8888 target 6 nodeState16 :=
  joinSelected (ps := []) (codes := (readCodes 34 0x69cc3369c86469cd3669cd36a6c4984974974d7864497497d33497a6ea6e497d3669cd3669c7971d82dc2dc1d8d173ee3eed17)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro)

def group9_4States : List Position := (readCodes 3 0xe52d52c52).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_4 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1060], .cut 14 [1060], .cut 6 [1060]] (by decide +kernel)

def nodeState17 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5500000044000000, 0x5555000044440000], 6124895494364725248, 71776849219027080, 6148820867389587456, 3)

def group17_0States : List Position := (readCodes 2 0x250150).map (stepNumber 0xffffaaaacccc8888 nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 5 [1061]] (by decide +kernel)

def nodeState18 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5500aaaa44008888, 0x5555000044440000], 6125083141485922440, 187647121197192, 6124895494364725248, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xffffaaaacccc8888 target 5 nodeState18 :=
  joinSelected (ps := []) (codes := (readCodes 44 0x1d869c1d71d7864e2cf2e8641d88641d8c644984974974d74970d82dc497864497497d3349c49cf264dc1d80dc7977978644dc4dca644974dc497a66d171e61d8d17)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xffffaaaacccc8888 target 6 nodeState17 :=
  joinSelected (ps := (group17_0States ++ ([nodeState18] ++ []))) (codes := (readCodes 27 0x69c864c33c33864864e3be3b8644984974974d7497fbbfbb497864497497d33797000d17000000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group17_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState18] from ⟨nodeBound18, True.intro⟩) (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro)))

def nodeState19 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0x30302020c0c0808, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000], 217019414859221000, 1085097073487644680, 3689330052606757000, 0)

def group19_0States : List Position := (readCodes 2 0x230130).map (stepNumber 0xffffaaaacccc8888 nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xffffaaaacccc8888 target 6 nodeState19 :=
  joinSelected (ps := (group19_0States ++ [])) (codes := (readCodes 29 0x69cd3769cfbe69c7a069c7a0fbbd37d3369c7a069c7a08644977974dc4dc7971d82dc2dc1d8d17000000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group9_5States : List Position := (readCodes 5 0xd53c53f43e43d43).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_5 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 15 [], .cut 16 [1060], .cut 11 [1060]] (by decide +kernel)

def nodeState20 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xa0a0a0a08080808, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5555000044440000], 723401728347080712, 1085097073487644680, 6148820867389587456, 2)

def group20_0States : List Position := (readCodes 2 0x230130).map (stepNumber 0xffffaaaacccc8888 nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xffffaaaacccc8888 target 5 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1060], .cut 5 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xffffaaaacccc8888 target 6 nodeState20 :=
  joinSelected (ps := (group20_0States ++ [])) (codes := (readCodes 23 0x7a0c337a086449869c864c33864c334d87974dc4dc7971d82dc2dc1d8d17000000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group20_0 (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def nodeState21 : Position := ([0xcccc8888, 0xaaaa00008888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5050000040400000, 0x5555000044440000], 5787125522249023488, 1085097073487644680, 6148820867389587456, 3)

def nodeState22 : Position := ([0xcccc8888, 0xff00aa00cc0088, 0xf0f0a0a0c0c0808, 0x33332222cccc8888, 0x5050aaaa40408888, 0x5555000044440000], 5787313169370220680, 187647121197192, 5787125522249023488, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xffffaaaacccc8888 target 5 nodeState22 :=
  joinSelected (ps := []) (codes := (readCodes 44 0x1d769c1d71d81d7d281d78641d88641d8c644981d70d70d70d80d84974978644d84d8d371d73d71d74dc1d87977973d8864797797a647974dc4d87971d8d17d17a5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffaaaacccc8888 target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xffffaaaacccc8888 target 6 nodeState21 :=
  joinSelected (ps := ([nodeState22] ++ [])) (codes := (readCodes 19 0x7a069cc3369c864864d37d378644974dc7977974dc0001e6d17d171e6)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 5 [nodeState22] from ⟨nodeBound22, True.intro⟩) (show verifiedNodes 0xffffaaaacccc8888 target 5 [] from True.intro))

def group9_6States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffaaaacccc8888 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_6 : verifiedNodes 0xffffaaaacccc8888 target 6 group9_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [], .cut 9 [1060], .cut 10 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffaaaacccc8888 target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ ([nodeState12] ++ (group9_2States ++ ([nodeState15] ++ (group9_3States ++ ([nodeState16] ++ (group9_4States ++ ([nodeState17] ++ ([nodeState19] ++ (group9_5States ++ ([nodeState20] ++ ([nodeState21] ++ (group9_6States ++ [])))))))))))))))) (codes := (readCodes 168 0x86469c69c000c33fc0c33000c3369c69c000864fc08640004d869c4980004977a049700049769c4970004d87a04d7000fbb864864000497d37497000497864497000fbbd37d330004dcd3649c00079769c797000797d367970004dc69c798000fb7864864000797a6c797000797864797000fb7a6ca640007974974970004dca6e4dc0004dc497497000797a6e6970000000001d70000008648640001d8c331d80001d88641d8000000c33c640001d88660d80002dc4974970002dc8662dc0001d84974970002dc0000dc0001d87977970001d80001d80002dc7977970001e669c69c000d17d36d17000d1769cd170001e6d36d180000000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group9_2 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group9_3 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group9_4 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group9_5 (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append (show verifiedNodes 0xffffaaaacccc8888 target 6 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append group9_6 (show verifiedNodes 0xffffaaaacccc8888 target 6 [] from True.intro))))))))))))))))

end Rowsffffaaaacccc8888h9

end SixInput128114
