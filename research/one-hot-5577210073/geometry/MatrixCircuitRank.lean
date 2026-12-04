import MatrixPrice
import PEqualNP.Defs.Represents
import PEqualNP.Library.Helpers.CircuitSupportBounds
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.OfFn

namespace PEqualNP.GeometricCircuitCertificate
open CircuitLowerBounds SyntacticMultilinear
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.FleetCertificates

private theorem rank_of_equal_unseen_rows {α β K : Type*}
    [Fintype α] [Fintype β] [Field K] (M : Matrix α β K) (seen : Finset α)
    (agree : ∀ i ∉ seen, ∀ j ∉ seen, M i = M j) : M.rank ≤ seen.card + 1 := by
  classical
  let rows := Finset.univ.image (fun i => M i)
  let index (i : α) : ↥rows := ⟨M i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let distinct : Matrix ↥rows β K := fun r => r.val
  have rank : M.rank ≤ rows.card := by
    calc
      M.rank = (distinct.submatrix index id).rank := rfl
      _ ≤ distinct.rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ Fintype.card ↥rows := distinct.rank_le_card_height
      _ = rows.card := Fintype.card_coe _
  by_cases missing : ∃ i, i ∉ seen
  · obtain ⟨i,hi⟩ := missing
    have subset : rows ⊆ insert (M i) (seen.image (fun j => M j)) := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases hj : j ∈ seen
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
      · exact Finset.mem_insert.mpr (Or.inl (agree j hj i hi))
    exact rank.trans ((Finset.card_le_card subset).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)))
  · have all : seen = Finset.univ := Finset.eq_univ_of_forall (fun i => by by_contra h; exact missing ⟨i,h⟩)
    subst all
    simpa using M.rank_le_card_height.trans (Nat.le_succ _)

private theorem unseen_inputs {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (ha : a ∉ s) (hb : b ∉ s) :
    ∀ i ∈ s, decide (i=a) = decide (i=b) := by
  intro i hi
  have ia : i ≠ a := fun e => ha (e ▸ hi)
  have ib : i ≠ b := fun e => hb (e ▸ hi)
  simp [ia,ib]

/-- For rectangular one-hot tables, any scalar encoding of the two output
values gives a rank bound on total gates, including gates that use negation. -/
theorem matrix_rank_gate_bound {n m : Nat} {K : Type*} [Field K]
    (A : Fin n → Fin m → Bool) (code : Bool → K) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (rep : Represents.Represents A C) :
    2 * (Matrix.of (fun i j => code (A i j))).rank ≤ C.size + 3 := by
  classical
  let S := support (n+m) C C.output
  let labeled : Finset (Fin n ⊕ Fin m) := S.map finSumFinEquiv.symm.toEmbedding
  have compatible {a a' : Fin n} {b b' : Fin m}
      (left : ∀ i ∈ labeled.toLeft, decide (i=a) = decide (i=a'))
      (right : ∀ i ∈ labeled.toRight, decide (i=b) = decide (i=b')) : A a b = A a' b' := by
    rw [← rep, ← rep]
    unfold Represents.oneEach
    rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
    apply wire_eq_of_agree_on_support
    intro i hi
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    have hj : j ∈ labeled := Finset.mem_map.mpr ⟨_,hi,finSumFinEquiv.symm_apply_apply j⟩
    cases j with
    | inl i => simpa [finSumFinEquiv_apply_left,Fin.append_left'] using left i (Finset.mem_toLeft.mpr hj)
    | inr i => simpa [finSumFinEquiv_apply_right,Fin.append_right] using right i (Finset.mem_toRight.mpr hj)
  let M := Matrix.of (fun i j => code (A i j))
  have rows : M.rank ≤ labeled.toLeft.card + 1 := by
    apply rank_of_equal_unseen_rows
    intro i hi j hj
    funext t
    exact congrArg code (compatible (b:=t) (b':=t) (unseen_inputs (s:=labeled.toLeft) hi hj) (by simp))
  have cols : M.transpose.rank ≤ labeled.toRight.card + 1 := by
    apply rank_of_equal_unseen_rows
    intro i hi j hj
    funext t
    exact congrArg code (compatible (a:=t) (a':=t) (by simp) (unseen_inputs (s:=labeled.toRight) hi hj))
  rw [Matrix.rank_transpose] at cols
  have total : labeled.toLeft.card + labeled.toRight.card = S.card :=
    Finset.card_toLeft_add_card_toRight.trans (Finset.card_map _)
  have gates : S.card ≤ C.size + 1 := card_support_le_size_succ _ C C.output fan
  change 2 * M.rank ≤ C.size + 3
  omega

/-- The same field rank gives both the tensor price and a size bound for every
circuit representing the square table on its one-hot promise. -/
theorem matrix_price_and_gate_bound {n : Nat} {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) (A : Fin n → Fin n → Bool) (code : Bool → K)
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (rep : Represents.Represents A C)
    (positive : 0 < (Matrix.of (fun i j => code (A i j))).rank) :
    let M := Matrix.of (fun i j => code (A i j))
    P.price (tableTensor M) p = dist (p 0) (p 1) * Real.logb 2 M.rank ∧
      2 * M.rank ≤ C.size + 3 :=
  ⟨table_price_rank _ positive P p, matrix_rank_gate_bound A code C fan rep⟩

#print axioms matrix_rank_gate_bound
#print axioms matrix_price_and_gate_bound
end PEqualNP.GeometricCircuitCertificate
