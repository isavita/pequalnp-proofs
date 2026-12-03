import PricedCut
import Cheap11545963
import Cheap11895147
import Cheap11906059
import Cheap11906400
import Cheap371723
import Cheap372064
import Cheap11627
import Cheap360811
import Cheap3247203
import Cheap3148899
import Cheap3244131
import Cheap3247107

namespace PEqualNP.Outside.V_meta_123881_aux
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def basePrices9 : List (ℕ × ℕ) := [(11545963, 7), (11895147, 7), (11906059, 7), (11906400, 7), (371723, 6), (372064, 6), (11627, 6), (360811, 6), (3247203, 6), (3148899, 5), (3244131, 5), (3247107, 5)]
private theorem priceValid9 : ∀ p ∈ basePrices9, localRefute INP_ALL p.1 (p.2-1) 8 := ball_cons (unboundedNegations cheap11545963) (ball_cons (unboundedNegations cheap11895147) (ball_cons (unboundedNegations cheap11906059) (ball_cons (unboundedNegations cheap11906400) (ball_cons (unboundedNegations cheap371723) (ball_cons (unboundedNegations cheap372064) (ball_cons (unboundedNegations cheap11627) (ball_cons (unboundedNegations cheap360811) (ball_cons (unboundedNegations cheap3247203) (ball_cons (unboundedNegations cheap3148899) (ball_cons (unboundedNegations cheap3244131) (ball_cons (unboundedNegations cheap3247107) (ball_nil))))))))))))
private noncomputable def cert9 : { _u : Unit // checkPricedCut INP_ALL 11906411 8 8 basePrices9 = true } := ⟨(), by decide +kernel⟩
theorem cutBase9 : localRefute INP_ALL 11906411 8 8 := verifiedPricedCut priceValid9 cert9.2

end PEqualNP.Outside.V_meta_123881_aux
