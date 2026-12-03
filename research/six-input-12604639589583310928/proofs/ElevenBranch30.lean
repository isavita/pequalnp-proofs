import ElevenBranch29

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState91 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x33303330fff0fff, 0xf0f0f0f0f0f0f0f, 0x5555555555555555], 230531523772616703, 1152657617789587455, 3689348818177884159, 0)

def group91_0States : List Position := (readCodes 22 0xf53e53d53c53f43e43d43c43f32e32d32c32f31e31d31c31f30730e30d30530c30).map (stepNumber 0xffffffffffffffff nodeState91)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group91_0 : verifiedNodes 0xffffffffffffffff target 6 group91_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 43 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 22 [], .cut 27 [1060], .cut 22 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound91 : excluded 0xffffffffffffffff target 7 nodeState91 :=
  joinSelected (ps := (group91_0States ++ [])) (codes := (readCodes 80 0x86414514500082334d34d00082314514500086434d34d000927005005000823b2b20d000823005005000927b2b923000b2782371500045aa2b71500045a82345a000b27a2ba2300070d82370d000156c3315600015682315600070dc3370d000b0d000b0d000905823905000905000905000b0d823b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group91_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group90_2States : List Position := (readCodes 23 0xf65e65d65c65f64b64e64a64d64964c64864f54b54e54a54654254d54954c54854454).map (stepNumber 0xffffffffffffffff nodeState90)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group90_2 : verifiedNodes 0xffffffffffffffff target 7 group90_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 27 [1060], .cut 47 [], .cut 79 [], .cut 22 [], .cut 22 [], .cut 79 [], .cut 27 [1060], .cut 85 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 85 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 79 [], .cut 22 [], .cut 79 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound90 : excluded 0xffffffffffffffff target 8 nodeState90 :=
  joinSelected (ps := (group90_0States ++ (group90_1States ++ ([nodeState91] ++ (group90_2States ++ []))))) (codes := (readCodes 160 0x864145145000823bb0823000823145145000864bb086300000014514500000034d34d00000014514500000034d34d00000082382300000000000000000082382300000000000000045661a41600000514500500000561a00500045614504500000082382300000592700500000582300500000092792300000000020d00045a14514500000034d34d00000014514500045a34d34d00000082382300045aa2b45a00045a82345a000000a2ba2300000000071500000000500500045a00045a00070d00070d00015600015600015600015600070d00070d000b0d000b0d000905000905000905000905000b0d000b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group90_0 (verified_append group90_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState91] from ⟨nodeBound91, True.intro⟩) (verified_append group90_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group71_6States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_6 : verifiedNodes 0xffffffffffffffff target 8 group71_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 12 [], .cut 3 [], .cut 47 [], .cut 47 [], .cut 3 [], .cut 3 [], .cut 87 [1061], .cut 3 []] (by decide +kernel)

def nodeState92 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group92_0States : List Position := (readCodes 32 0xc63f53753e53653d53553c53453f43e43d43c43d52952552f51751e51651d51551c51451f50750e50650d50550c50450).map (stepNumber 0xffffffffffffffff nodeState92)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group92_0 : verifiedNodes 0xffffffffffffffff target 7 group92_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [], .cut 34 [1061], .cut 24 [], .cut 79 [], .cut 4 [], .cut 79 [], .cut 79 [], .cut 34 [1061], .cut 79 [], .cut 34 [1061], .cut 58 [], .cut 79 [], .cut 58 [], .cut 79 [], .cut 79 [], .cut 34 [1061], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 34 [1061], .cut 21 [], .cut 79 [], .cut 22 [], .cut 79 [], .cut 79 [], .cut 34 [1061], .cut 82 [1059]] (by decide +kernel)

def group92_1States : List Position := (readCodes 22 0xf65b65765f64e64664d64c64464f54754e54654d54554c54454f63763e63d63563).map (stepNumber 0xffffffffffffffff nodeState92)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group92_1 : verifiedNodes 0xffffffffffffffff target 7 group92_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [], .cut 84 [1027], .cut 84 [1027], .cut 21 [], .cut 31 [], .cut 79 [], .cut 34 [1061], .cut 22 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 34 [1061], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 26 [], .cut 79 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound92 : excluded 0xffffffffffffffff target 8 nodeState92 :=
  joinSelected (ps := (group92_0States ++ (group92_1States ++ []))) (codes := (readCodes 120 0x34d000864145145000823000823000823145145000864000863000823000823000a2b000a2b000a2b000a2b00082300082300045600041600000514500500000500000500045614504500000500000500020d00020d00020d00020d000005000005000bab823823000005927005000005823005000bab92792300000000071500015600015600070d00070d00070d00070d000156000156000905000905000b0d000b0d000b0d000b0d000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group92_0 (verified_append group92_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group71_7States : List Position := (readCodes 5 0xc53f43e43d43c43).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_7 : verifiedNodes 0xffffffffffffffff target 8 group71_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 47 [], .cut 47 [], .cut 12 [], .cut 12 []] (by decide +kernel)

def nodeState93 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def group93_0States : List Position := (readCodes 32 0xf53b53e53653f62b62762362e62662d62562c62862462062f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffffffffff nodeState93)


end SixInput128114.RootEleven
