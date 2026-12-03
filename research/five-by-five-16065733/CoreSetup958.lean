import CoreBasis958
import CoreCheap958m229607
import CoreCheap958m372075
import CoreCheap958m506895
import CoreCheap958m11627
import CoreCheap958m473102
import CoreCheap958m236551
import CoreCheap958m360811
import CoreCheap958m439725
import CoreCheap958m507360
import CoreCheap958m372064
import CoreCheap958m439309
import CoreCheap958m495
import CoreCheap958m7399
import CoreCheap958m14798
import CoreCheap958m202950
import CoreCheap958m459214
import CoreCheap958m371723
import CoreCheap958m363

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coreCuts958 : List (Nat × Nat) := [(229607, 8), (372075, 8), (506895, 8), (11627, 7), (473102, 7), (236551, 7), (360811, 7), (439725, 8), (507360, 8), (372064, 7), (439309, 7), (495, 6), (7399, 6), (14798, 6), (202950, 6), (459214, 6), (371723, 6), (363, 5)]
theorem corePrices958 : ∀ p ∈ coreCuts958, localRefute coreBasis958 p.1 (p.2-1) 10 := ball_cons (unboundedNegations coreCheap958m229607) (ball_cons (unboundedNegations coreCheap958m372075) (ball_cons (unboundedNegations coreCheap958m506895) (ball_cons (unboundedNegations coreCheap958m11627) (ball_cons (unboundedNegations coreCheap958m473102) (ball_cons (unboundedNegations coreCheap958m236551) (ball_cons (unboundedNegations coreCheap958m360811) (ball_cons (unboundedNegations coreCheap958m439725) (ball_cons (unboundedNegations coreCheap958m507360) (ball_cons (unboundedNegations coreCheap958m372064) (ball_cons (unboundedNegations coreCheap958m439309) (ball_cons (unboundedNegations coreCheap958m495) (ball_cons (unboundedNegations coreCheap958m7399) (ball_cons (unboundedNegations coreCheap958m14798) (ball_cons (unboundedNegations coreCheap958m202950) (ball_cons (unboundedNegations coreCheap958m459214) (ball_cons (unboundedNegations coreCheap958m371723) (ball_cons (unboundedNegations coreCheap958m363) (ball_nil))))))))))))))))))
def coreW958v0: W := packedInput 480 0xffff0000 0xc0c0c0c0c0c0c0c 0x1000000001000000041001000 0x0
def coreW958v1: W := packedInput 15360 0xffff00000000 0x3030303030303030 0x40040000040000001000000001 0x0
def coreW958v2: W := packedInput 491520 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0x40000041040000000000040000 0x0
def coreW958v3: W := packedInput 33825 0xff000000ff 0x4444444444444444 0x41040000000000001000000 0x0
def coreW958v4: W := packedInput 135300 0xff00ff00 0xa0a0a0a0a0a0a0a0 0x41000000000040001000040040 0x0
def coreW958v5: W := packedInput 270600 0xff00ff0000000000 0xa0a0a0a0a0a0a0a 0x1001000000000040000001 0x0
def coreWords958: List W := [coreW958v0, coreW958v1, coreW958v2, coreW958v3, coreW958v4, coreW958v5]
theorem coreCfg958 : checkInputs coreBasis958 507375 337093 170282 0xffffffffffffffff 0x820820820820820820820820820 0x9649249249238e28a38e38e28a2 10 coreCuts958 coreWords958 = true := by decide +kernel
def coreRoots958 := initialStates coreWords958 0xffffffffffffffff 0x820820820820820820820820820 0x9649249249238e28a38e38e28a2 10

end PEqualNP.Outside.V_meta_123881_aux
