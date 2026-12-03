import TableSearch

namespace PEqualNP.Outside.V_meta_123881_aux

theorem checkedCases {α : Type} (p : α → Bool) {xs ys : List α} (same : xs = ys)
    (each : ∀ x ∈ ys, p x = true) : xs.all p = true :=
  same.symm ▸ List.all_eq_true.mpr each

end PEqualNP.Outside.V_meta_123881_aux
