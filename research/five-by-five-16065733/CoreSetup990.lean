import CoreBasis990
import CoreCheap990m360811
import CoreCheap990m236775
import CoreCheap990m506895
import CoreCheap990m7399
import CoreCheap990m439309
import CoreCheap990m229607
import CoreCheap990m371723
import CoreCheap990m13741
import CoreCheap990m473550
import CoreCheap990m507360
import CoreCheap990m236768
import CoreCheap990m473102
import CoreCheap990m495
import CoreCheap990m11627
import CoreCheap990m304425
import CoreCheap990m426413
import CoreCheap990m15375
import CoreCheap990m169125

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coreCuts990 : List (Nat × Nat) := [(360811, 8), (236775, 8), (506895, 8), (7399, 7), (439309, 7), (229607, 7), (371723, 7), (13741, 7), (473550, 8), (507360, 8), (236768, 7), (473102, 7), (495, 6), (11627, 6), (304425, 6), (426413, 6), (15375, 6), (169125, 6)]
theorem corePrices990 : ∀ p ∈ coreCuts990, localRefute coreBasis990 p.1 (p.2-1) 10 := ball_cons (unboundedNegations coreCheap990m360811) (ball_cons (unboundedNegations coreCheap990m236775) (ball_cons (unboundedNegations coreCheap990m506895) (ball_cons (unboundedNegations coreCheap990m7399) (ball_cons (unboundedNegations coreCheap990m439309) (ball_cons (unboundedNegations coreCheap990m229607) (ball_cons (unboundedNegations coreCheap990m371723) (ball_cons (unboundedNegations coreCheap990m13741) (ball_cons (unboundedNegations coreCheap990m473550) (ball_cons (unboundedNegations coreCheap990m507360) (ball_cons (unboundedNegations coreCheap990m236768) (ball_cons (unboundedNegations coreCheap990m473102) (ball_cons (unboundedNegations coreCheap990m495) (ball_cons (unboundedNegations coreCheap990m11627) (ball_cons (unboundedNegations coreCheap990m304425) (ball_cons (unboundedNegations coreCheap990m426413) (ball_cons (unboundedNegations coreCheap990m15375) (ball_cons (unboundedNegations coreCheap990m169125) (ball_nil))))))))))))))))))
def coreW990v0: W := packedInput 480 0xffff0000 0xc0c0c0c0c0c0c0c 0x1000000040000001001001000 0x0
def coreW990v1: W := packedInput 15360 0xffff00000000 0x3030303030303030 0x40001000000000040000001 0x0
def coreW990v2: W := packedInput 491520 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0x1000041000000040000040000 0x0
def coreW990v3: W := packedInput 67650 0xff000000ff0000 0x1111111111111111 0x40041000000000040001000000 0x0
def coreW990v4: W := packedInput 135300 0xff00ff00 0xa0a0a0a0a0a0a0a0 0x1040000000001000000001 0x0
def coreW990v5: W := packedInput 270600 0xff00ff0000000000 0xa0a0a0a0a0a0a0a 0x40000000001000000040040040 0x0
def coreWords990: List W := [coreW990v0, coreW990v1, coreW990v2, coreW990v3, coreW990v4, coreW990v5]
theorem coreCfg990 : checkInputs coreBasis990 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 0x9249249248e38a28e38e38e28a2 10 coreCuts990 coreWords990 = true := by decide +kernel
def coreRoots990 := initialStates coreWords990 0xffffffffffffffff 0x820820820820820820820820820 0x9249249248e38a28e38e38e28a2 10

end PEqualNP.Outside.V_meta_123881_aux
