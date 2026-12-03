import PEqualNP.Library.TensorRectangleCertificate
import PEqualNP.MetaComplexity.Helpers.RepReads

namespace PEqualNP.TensorRectangleCertificate

open scoped BigOperators
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Rows with a positive entry. -/
def activeRows {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : Finset X :=
  Finset.univ.filter fun x => ∃ y, A x y = true

/-- On a one-hot input, a monotone circuit must read each such row wire. -/
def forcedRows {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : Finset X :=
  Finset.univ.filter fun x => ∃ y, A x y = true ∧ ∃ z, A z y = false

private lemma forced_active {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    forcedRows A ⊆ activeRows A := by
  intro x hx
  obtain ⟨y,h,_⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,h⟩

section Independent
variable {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → Bool)

private lemma isForced_product (x : ∀ i, X i) :
    x ∈ forcedRows (tableProduct A) ↔
      (∀ i, x i ∈ activeRows (A i)) ∧ ∃ j, x j ∈ forcedRows (A j) := by
  classical
  simp only [forcedRows, activeRows, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y,hy,z,hz⟩
    have good : ∀ i, A i (x i) (y i) = true := of_decide_eq_true hy
    have bad : ¬∀ i, A i (z i) (y i) = true := of_decide_eq_false hz
    push Not at bad
    obtain ⟨j,hj⟩ := bad
    exact ⟨fun i => ⟨y i,good i⟩,j,y j,good j,z j,by simpa using hj⟩
  · rintro ⟨active,j,b,hb,z,hz⟩
    choose y hy using active
    let ys := Function.update y j b
    refine ⟨ys,decide_eq_true ?_,Function.update x j z,decide_eq_false ?_⟩
    · intro i
      by_cases e : i = j
      · subst i; simpa [ys] using hb
      · simpa [ys,Function.update_of_ne e] using hy i
    · intro h
      have atj := h j
      simp [ys,hz] at atj

/-- The number of forced rows, computed solely from the individual factors. -/
def productForcedCount : ℕ :=
  (∏ i, (activeRows (A i)).card) - ∏ i, ((activeRows (A i)).card - (forcedRows (A i)).card)

/-- An active row tuple is forced precisely when one coordinate can witness a change. -/
theorem forcedRows_product_card : (forcedRows (tableProduct A)).card = productForcedCount A := by
  classical
  let active := fun i => activeRows (A i)
  let quiet := fun i => active i \ forcedRows (A i)
  have subset : Fintype.piFinset quiet ⊆ Fintype.piFinset active := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hx i)).1
  have eq : forcedRows (tableProduct A) = Fintype.piFinset active \ Fintype.piFinset quiet := by
    ext x
    rw [isForced_product, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h,j,hj⟩
      exact ⟨h,fun none => (Finset.mem_sdiff.mp (none j)).2 hj⟩
    · rintro ⟨h,none⟩
      refine ⟨h,?_⟩
      by_contra! no
      exact none fun i => Finset.mem_sdiff.mpr ⟨h i,no i⟩
  rw [eq,Finset.card_sdiff_of_subset subset,Fintype.card_piFinset,Fintype.card_piFinset]
  simp [productForcedCount,quiet,active,Finset.card_sdiff_of_subset (forced_active _)]

end Independent

private lemma count_reindex {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : X → Y → Bool) (e : U ≃ X) (f : V ≃ Y) :
    (forcedRows (fun x y => A (e x) (f y))).card = (forcedRows A).card := by
  classical
  have iff (x : U) : x ∈ forcedRows (fun u v => A (e u) (f v)) ↔ e x ∈ forcedRows A := by
    simp only [forcedRows,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,h,z,hz⟩
      exact ⟨f y,h,e z,hz⟩
    · rintro ⟨y,h,z,hz⟩
      exact ⟨f.symm y,by simpa using h,e.symm z,by simpa using hz⟩
  apply Finset.card_bij (fun x _ => e x)
  · exact fun x hx => (iff x).1 hx
  · exact fun _ _ _ _ h => e.injective h
  · intro b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(iff a).2 hb,rfl⟩

/-- Each row tuple and each column tuple has a separate input wire. The two
factorwise counts bound the size of every monotone fan-in-two circuit. -/
theorem monotone_product_gate_bound {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → Bool)
    {n m : ℕ} (rows : Fin n ≃ (∀ i, X i)) (cols : Fin m ≃ (∀ i, Y i))
    (C : Circuit) (mono : Monotone2 C)
    (rep : PEqualNP.Represents.Represents (fun u v => tableProduct A (rows u) (cols v)) C) :
    productForcedCount A + productForcedCount (fun i y x => A i x y) ≤ C.size + 1 := by
  have stock := RepReads.reads_le (s := C.size) (A := fun u v => tableProduct A (rows u) (cols v))
    ⟨C,mono,le_rfl,rep⟩
  have left : RepReads.forcedL (fun u v => tableProduct A (rows u) (cols v)) =
      forcedRows (fun u v => tableProduct A (rows u) (cols v)) := by
    ext u
    simp [RepReads.forcedL,forcedRows]
  have right : RepReads.forcedR (fun u v => tableProduct A (rows u) (cols v)) =
      forcedRows (fun v u => tableProduct (fun i y x => A i x y) (cols v) (rows u)) := by
    ext v
    simp [RepReads.forcedR,forcedRows,tableProduct]
  rwa [left,right,count_reindex _ rows cols,count_reindex _ cols rows,
    forcedRows_product_card,forcedRows_product_card] at stock

end PEqualNP.TensorRectangleCertificate
