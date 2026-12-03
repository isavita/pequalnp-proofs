import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15

def acceptedWithCuts (raw : List ℕ) (area k nu : ℕ) (cuts : List (ℕ × ℕ)) : Bool :=
  let value := TARGET_FULL &&& area
  let comparisons := 2 ^ (mkPairs area value (List.range NM)).length - 1
  let words := inputWords raw area value cuts
  let guard := packedGuard cuts.length
  let initial := packedBInit k cuts
  checkInputs raw area value (area ^^^ value) comparisons guard initial k cuts words &&
    (initialStates words comparisons guard initial k).all
      (fun s => !noptF area value (area ^^^ value) comparisons guard k nu s.ls s.pz s.ws)

theorem certifiedWithCuts {raw : List ℕ} {area k nu : ℕ} {cuts : List (ℕ × ℕ)}
    (checked : acceptedWithCuts raw area k nu cuts = true)
    (prices : ∀ p ∈ cuts, localRefute raw p.1 (p.2 - 1) nu) :
    localRefute raw area k nu := by
  unfold acceptedWithCuts at checked
  simp only [Bool.and_eq_true] at checked
  exact checkLocalSearch checked.1 prices checked.2

end PEqualNP.Outside.V_meta_124687__k15
