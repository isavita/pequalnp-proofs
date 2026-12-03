import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux

theorem unboundedNegations {raw : List ℕ} {area k nu : ℕ}
    (lower : localRefute raw area k k) : localRefute raw area k nu :=
  fun build => lower (build_cap_k build)

def checkPricedCut (raw : List ℕ) (area k nu : ℕ) (cuts : List (ℕ × ℕ)) : Bool :=
  let value := TARGET_FULL &&& area
  let comparisons := 2 ^ (mkPairs area value (List.range NM)).length - 1
  let guard := packedGuard cuts.length
  let allowance := packedBInit k cuts
  let words := inputWords raw area value cuts
  checkInputs raw area value (area ^^^ value) comparisons guard allowance k cuts words &&
    (initialStates words comparisons guard allowance k).all
      (fun s => !noptF area value (area ^^^ value) comparisons guard k nu s.ls s.pz s.ws)

theorem verifiedPricedCut {raw : List ℕ} {area k nu : ℕ} {cuts : List (ℕ × ℕ)}
    (prices : ∀ p ∈ cuts, localRefute raw p.1 (p.2-1) nu)
    (certificate : checkPricedCut raw area k nu cuts = true) : localRefute raw area k nu := by
  unfold checkPricedCut at certificate
  simp only [Bool.and_eq_true] at certificate
  exact checkLocalSearch certificate.1 prices certificate.2

end PEqualNP.Outside.V_meta_123881_aux
