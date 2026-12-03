import SynthesisBounds

namespace SixInput128114
open SynthesisBounds PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : Nat := 12604639589583310928

theorem two_negations {C : Circuit} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf target x) :
    2 ≤ C.gates.countP isNotG :=
  markov2_of_chain (p0 := 20) (p1 := 52) (p2 := 54) (p3 := 62) legal computes
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms two_negations

end SixInput128114
