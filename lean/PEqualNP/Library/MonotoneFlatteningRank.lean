import PEqualNP.Library.MonotoneInputCertificate

/-!
# Flattening rank as a lower bound on the number of OR gates

An input certificate at a rejected cell covers the accepted entries of a one-hot
table by whole rows and columns. Any matrix supported on those entries factors
through the selected coordinates. For the incidence matrix, the reported bound
also covers the constant tables. Flattening rank multiplies on independent
factors, as in §2.1 of the tensor manuscript.
-/

namespace PEqualNP.MonotoneFlatteningRank
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneInputCertificate TensorRectangleCertificate
open Finset

private def entry {K : Type*} [Zero K] {n m : Nat} (B : Matrix (Fin n) (Fin m) K) (x y : Nat) : K :=
  if hx : x < n then if hy : y < m then B ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0

private theorem entry_fin {K : Type*} [Zero K] {n m : Nat} (B : Matrix (Fin n) (Fin m) K) (x : Fin n) (y : Fin m) :
    entry B x.val y.val = B x y := by simp [entry,x.isLt,y.isLt]

/-- A cover of the nonzero entries by rows and columns bounds matrix rank.
Column indices in the cover are offset by the row count. -/
theorem rank_le_coordinate_cover {K : Type*} [Field K] {n m : Nat}
    (B : Matrix (Fin n) (Fin m) K) (S : Finset Nat)
    (cover : ∀ i j, B i j ≠ 0 → i.val ∈ S ∨ n+j.val ∈ S) : B.rank ≤ S.card := by
  classical
  let L : Matrix (Fin n) (↥S) K := fun i z =>
    if i.val ∈ S then (if z.val = i.val then 1 else 0)
    else if n ≤ z.val then entry B i.val (z.val-n) else 0
  let R : Matrix (↥S) (Fin m) K := fun z j =>
    if z.val < n then entry B z.val j.val else if z.val = n+j.val then 1 else 0
  have factor : L * R = B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases row : i.val ∈ S
    · let t : ↥S := ⟨i.val,row⟩
      rw [Fintype.sum_eq_single t (fun z other => by
        have ne : z.val ≠ i.val := fun eq => other (Subtype.ext eq)
        simp [L,row,ne])]
      simp [L,R,row,t,i.isLt,entry_fin]
    · by_cases col : n+j.val ∈ S
      · let t : ↥S := ⟨n+j.val,col⟩
        rw [Fintype.sum_eq_single t (fun z other => by
          have ne : z.val ≠ n+j.val := fun eq => other (Subtype.ext eq)
          by_cases hz : z.val < n
          · simp [L,row,Nat.not_le_of_lt hz]
          · simp [R,hz,ne])]
        simp [L,R,row,t,entry_fin]
      · have zero : B i j = 0 := by
          by_contra nz
          exact (cover i j nz).elim row col
        rw [zero]
        apply sum_eq_zero
        intro z _
        have ne : z.val ≠ n+j.val := fun eq => col (eq ▸ z.property)
        by_cases hz : z.val < n
        · simp [L,row,Nat.not_le_of_lt hz]
        · simp [R,hz,ne]
  calc
    B.rank = (L*R).rank := congrArg Matrix.rank factor.symm
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (↥S) := Matrix.rank_le_card_width _
    _ = S.card := Fintype.card_coe _

/-- For any matrix supported on the accepted cells, its rank is at most one
more than the OR count whenever the Boolean table has a rejected cell. -/
theorem supported_rank_or_bound {K : Type*} [Field K] {n m : Nat} (A : Fin n → Fin m → Bool)
    (B : Matrix (Fin n) (Fin m) K) (supp : ∀ i j, B i j ≠ 0 → A i j = true)
    (rejected : ∃ x y, A x y = false) (C : Circuit) (hm : Monotone2 C) (rep : Represents.Represents A C) :
    B.rank ≤ gateCount true C + 1 := by
  obtain ⟨x,y,zero⟩ := rejected
  let inputs (p : Fin n × Fin m) := Represents.oneEach p.1 p.2
  obtain ⟨S,budget,_,cover⟩ := input_certificate C hm inputs (n+m)
    (fun _ => by simp [inputs,Represents.oneEach]) (x,y) false ((rep x y).trans zero)
  apply (rank_le_coordinate_cover B S ?_).trans budget
  intro i j nz
  have pos : C.eval (inputs (i,j)) ≠ false := Bool.not_eq_false _ |>.mpr ((rep i j).trans (supp i j nz))
  obtain ⟨k,hk,on⟩ := cover (i,j) pos
  rcases (oneEach_on i j k).mp (Bool.not_eq_false _ |>.mp on) with e | e
  · exact Or.inl (e ▸ hk)
  · exact Or.inr (e ▸ hk)

/-- Every Boolean incidence matrix over every field has rank at most the
number of OR gates plus one in any monotone fan-in-two circuit for its table. -/
theorem incidence_rank_or_bound (K : Type*) [Field K] {n m : Nat} (A : Fin n → Fin m → Bool)
    (C : Circuit) (hm : Monotone2 C) (rep : Represents.Represents A C) :
    (incidence K A).rank ≤ gateCount true C + 1 := by
  classical
  by_cases empty : ∃ i j, A i j = false
  · apply supported_rank_or_bound A _ _ empty C hm rep
    intro i j nz
    cases h : A i j <;> simp_all [incidence]
  · have full (i : Fin n) (j : Fin m) : A i j = true := Bool.not_eq_false _ |>.mp (fun h => empty ⟨i,j,h⟩)
    have eq : incidence K A = Matrix.vecMulVec (fun _ => (1 : K)) (fun _ => 1) := by
      ext i j
      simp [incidence,Matrix.vecMulVec_apply,full]
    rw [eq]
    exact (Matrix.rank_vecMulVec_le _ _).trans (by omega)

/-- The product of the individual flattening ranks lower-bounds the OR count
plus one in every enumeration of a finite independent product. -/
theorem tensor_flattening_or_bound (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (A : ∀ i, X i → Y i → Bool) {n m : Nat} (rows : Fin n ≃ (∀ i, X i)) (cols : Fin m ≃ (∀ i, Y i))
    (C : Circuit) (hm : Monotone2 C)
    (rep : Represents.Represents (fun x y => tableProduct A (rows x) (cols y)) C) :
    (∏ i, (incidence K (A i)).rank) ≤ gateCount true C + 1 := by
  have h := incidence_rank_or_bound K _ C hm rep
  change ((incidence K (tableProduct A)).submatrix rows cols).rank ≤ _ at h
  rwa [Matrix.rank_submatrix, (tensorProduct_certificates K A).1] at h

#print axioms rank_le_coordinate_cover
#print axioms supported_rank_or_bound
#print axioms incidence_rank_or_bound
#print axioms tensor_flattening_or_bound
end PEqualNP.MonotoneFlatteningRank
