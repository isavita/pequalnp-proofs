import PaidTable
import PaidGround

namespace PaidCircuit
open SynthesisBounds TableRestriction PEqualNP.MetaComplexity

def allInputs (t : Nat) : Bool :=
  varTabs.sublists.all fun s => s == varTabs ||
    (opposing full64 t &&& coveredPairs s != opposing full64 t)

lemma uniqueStart {t S k n} (all : allInputs t = true) (live : Live t S k n)
    (sub : S ⊆ varTabs.toFinset) : S = varTabs.toFinset := by
  let xs := varTabs.filter (fun v => v ∈ S)
  have same : xs.toFinset = S := by
    ext i
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have available : xs ∈ varTabs.sublists := List.mem_sublists.mpr List.filter_sublist
  have choice := List.all_eq_true.mp all xs available
  have separated := rows_covered (same.symm ▸ live : Live t xs.toFinset k n)
  change (xs == varTabs || (opposing full64 t &&& coveredPairs xs != opposing full64 t)) = true at choice
  rw [separated] at choice
  have eq : xs = varTabs := by simpa using choice
  exact same.symm.trans (congrArg List.toFinset eq)

lemma binaryFloor {r t price k n : Nat} {S : Finset Nat} (rz : r ≤ full64)
    (useful : constant r t = false) (value : LowU true r t price)
    (sub : S ⊆ varTabs.toFinset) (live : Live t S k n) : price ≤ k := by
  obtain ⟨p,plen,prog⟩ := projection rz useful live (varsOf true r) (by
    intro w hw proper
    exact mem_varsOf_of_norm rz (List.mem_toFinset.mp (sub hw)) (by simp [proper]))
  have floor := value p prog
  omega

lemma assembleLower {t r : Nat} (mask : wire t = t) (proper : trivW false full64 t = false)
    (start : allInputs t = true) (rz : r ≤ full64) (useful : constant r t = false)
    (floor : LowU true r t 10) (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP isNotG)
    (two : Excludes t (11,2,varTabs)) (three : Excludes t (10,3,varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : 14 ≤ s := by
  obtain ⟨C,legal,size,computes⟩ := hs
  obtain ⟨S,k,n,sub,hk,hn,live⟩ := circuit_live legal computes mask proper
  have essential := uniqueStart start live sub
  have binaries := binaryFloor rz useful floor sub live
  have negs := drop C legal computes
  have parts := countP_split C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  by_cases h2 : C.gates.countP isNotG ≤ 2
  · exact two k n (show k ≤ 11 by omega) (show n ≤ 2 by omega) live
  · exact three k n (show k ≤ 10 by omega) (show n ≤ 3 by omega) live

end PaidCircuit
