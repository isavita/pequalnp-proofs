import PricedCut
import Cheap7576800
import Cheap14071200
import Cheap11906400
import Cheap15153600
import Cheap372064
import Cheap473536
import Cheap236768
import Cheap439712
import Cheap15744480
import Cheap3247200
import Cheap12988800
import Cheap7347424

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def basePrices10 : List (ℕ × ℕ) := [(7576800, 7), (14071200, 7), (11906400, 7), (15153600, 7), (372064, 6), (473536, 6), (236768, 6), (439712, 6), (15744480, 6), (3247200, 5), (12988800, 5), (7347424, 5)]
private theorem priceValid10 : ∀ p ∈ basePrices10, localRefute INP_ALL p.1 (p.2-1) 8 := ball_cons (unboundedNegations cheap7576800) (ball_cons (unboundedNegations cheap14071200) (ball_cons (unboundedNegations cheap11906400) (ball_cons (unboundedNegations cheap15153600) (ball_cons (unboundedNegations cheap372064) (ball_cons (unboundedNegations cheap473536) (ball_cons (unboundedNegations cheap236768) (ball_cons (unboundedNegations cheap439712) (ball_cons (unboundedNegations cheap15744480) (ball_cons (unboundedNegations cheap3247200) (ball_cons (unboundedNegations cheap12988800) (ball_cons (unboundedNegations cheap7347424) (ball_nil))))))))))))
private noncomputable def cert10 : { _u : Unit // checkPricedCut INP_ALL 16236000 8 8 basePrices10 = true } := ⟨(), by decide +kernel⟩
theorem cutBase10 : localRefute INP_ALL 16236000 8 8 := verifiedPricedCut priceValid10 cert10.2

end PEqualNP.Outside.V_meta_123881_aux
