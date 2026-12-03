import OneHotRestriction
import Lower14

namespace Circuit1876247781

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Any product with an accepted cell in the second table inherits this table's
fourteen-gate lower bound, even with unrestricted use of NOT gates. -/
theorem product_lower_fourteen {p q : ℕ} (B : Fin p → Fin q → Bool)
    (u : Fin p) (v : Fin q) (accepted : B u v = true)
    (C : Circuit) (fan : FanInTwo C) (back : NestedCover.ReadsBack (6 * p + 6 * q) C)
    (correct : Represents.Represents (fun i j =>
      let row : Fin 6 × Fin p := finProdFinEquiv.symm i
      let col : Fin 6 × Fin q := finProdFinEquiv.symm j
      Nat.testBit 1876247781 (6 * row.1.val + col.1.val) && B row.2 col.2) C) : 14 ≤ C.size :=
  OneHotRestriction.tensor_gate_lower
    (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val))
    B u v accepted (b := NotBracket.notCount C)
    (fun D f r _ rep => Outside.V_meta_124687__k14_aux.Tn D f r rep)
    C fan back le_rfl correct

end Circuit1876247781

#print axioms PEqualNP.OneHotRestriction.circuit_restriction
#print axioms PEqualNP.OneHotRestriction.submatrix_circuit
#print axioms PEqualNP.OneHotRestriction.tensor_gate_lower
#print axioms Circuit1876247781.product_lower_fourteen
