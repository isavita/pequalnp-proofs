import CoreBasis991
import CoreCheap991m507360
import CoreCheap991m15855
import CoreCheap991m492015
import CoreCheap991m506895
import CoreCheap991m372075
import CoreCheap991m236775
import CoreCheap991m439725
import CoreCheap991m7399
import CoreCheap991m236768
import CoreCheap991m360811
import CoreCheap991m371723
import CoreCheap991m495
import CoreCheap991m506880
import CoreCheap991m13741
import CoreCheap991m426413
import CoreCheap991m439309
import CoreCheap991m439712
import CoreCheap991m11627

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coreCuts991 : List (Nat × Nat) := [(507360, 8), (15855, 8), (492015, 8), (506895, 8), (372075, 8), (236775, 8), (439725, 8), (7399, 7), (236768, 7), (360811, 7), (371723, 7), (495, 6), (506880, 6), (13741, 6), (426413, 6), (439309, 6), (439712, 6), (11627, 6)]
theorem corePrices991 : ∀ p ∈ coreCuts991, localRefute coreBasis991 p.1 (p.2-1) 10 := ball_cons (unboundedNegations coreCheap991m507360) (ball_cons (unboundedNegations coreCheap991m15855) (ball_cons (unboundedNegations coreCheap991m492015) (ball_cons (unboundedNegations coreCheap991m506895) (ball_cons (unboundedNegations coreCheap991m372075) (ball_cons (unboundedNegations coreCheap991m236775) (ball_cons (unboundedNegations coreCheap991m439725) (ball_cons (unboundedNegations coreCheap991m7399) (ball_cons (unboundedNegations coreCheap991m236768) (ball_cons (unboundedNegations coreCheap991m360811) (ball_cons (unboundedNegations coreCheap991m371723) (ball_cons (unboundedNegations coreCheap991m495) (ball_cons (unboundedNegations coreCheap991m506880) (ball_cons (unboundedNegations coreCheap991m13741) (ball_cons (unboundedNegations coreCheap991m426413) (ball_cons (unboundedNegations coreCheap991m439309) (ball_cons (unboundedNegations coreCheap991m439712) (ball_cons (unboundedNegations coreCheap991m11627) (ball_nil))))))))))))))))))
def coreW991v0: W := packedInput 15 0xffff 0x303030303030303 0x1000001000001000000000001 0x0
def coreW991v1: W := packedInput 480 0xffff0000 0xc0c0c0c0c0c0c0c 0x40001001000000000040000 0x0
def coreW991v2: W := packedInput 15360 0xffff00000000 0x3030303030303030 0x1000040040000000001000 0x0
def coreW991v3: W := packedInput 491520 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0x40000040040000040000000040 0x0
def coreW991v4: W := packedInput 67650 0xff000000ff0000 0x1111111111111111 0x1041040000000001000000000 0x0
def coreW991v5: W := packedInput 135300 0xff00ff00 0xa0a0a0a0a0a0a0a0 0x40000000001040000001000000 0x0
def coreW991v6: W := packedInput 270600 0xff00ff0000000000 0xa0a0a0a0a0a0a0a 0x1040040000000 0x0
def coreWords991: List W := [coreW991v0, coreW991v1, coreW991v2, coreW991v3, coreW991v4, coreW991v5, coreW991v6]
theorem coreCfg991 : checkInputs coreBasis991 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 0x9249249249238e38e28a28a28a2 10 coreCuts991 coreWords991 = true := by decide +kernel
def coreRoots991 := initialStates coreWords991 0xffffffffffffffff 0x820820820820820820820820820 0x9249249249238e38e28a28a28a2 10

end PEqualNP.Outside.V_meta_123881_aux
