import PEqualNP.Methods.TensorInversionComplexity

/-! The inversion count for independent conjunctions allows functions of
different arities and any bijection from block coordinates to circuit inputs. -/
namespace PEqualNP.Methods.MixedInversionComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Methods.RecoveredDrops PEqualNP.Methods.TensorInversionComplexity

/-- Recoveries add when two independently chosen blocks each attain a maximum. -/
theorem greatest_product {α β : Type*} [Preorder α] [Preorder β]
    {f : α → Bool} {g : β → Bool} {d e : ℕ}
    (hf : IsGreatest {k : ℕ | ∃ a b, Returns f k a b} d)
    (hg : IsGreatest {k : ℕ | ∃ a b, Returns g k a b} e) :
    IsGreatest {k : ℕ | ∃ a b, Returns (both f g) k a b} (d+e) := by
  obtain ⟨⟨a,b,ab⟩,capF⟩ := hf
  obtain ⟨⟨c,z,cz⟩,capG⟩ := hg
  refine ⟨⟨(a,c),(b,z),returns_product_iff.mpr ⟨d,e,rfl,ab,cz⟩⟩,?_⟩
  rintro k ⟨u,v,h⟩
  obtain ⟨i,j,rfl,hi,hj⟩ := returns_product_iff.mp h
  exact Nat.add_le_add (capF ⟨_,_,hi⟩) (capG ⟨_,_,hj⟩)

/-- Conjunction over the selected independent blocks. -/
noncomputable def onSet {ι : Type*} {α : ι → Type*} (s : Finset ι)
    (f : ∀ i, α i → Bool) (x : ∀ i, α i) : Bool := by
  classical exact decide (∀ i ∈ s, f i (x i) = true)

/-- The maximum number of recoveries adds over a finite family of independent,
satisfiable blocks. The ordered input spaces may differ between blocks. -/
theorem greatest_on {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, Inhabited (α i)] (f : ∀ i, α i → Bool) (d : ι → ℕ)
    (maxima : ∀ i, IsGreatest {k : ℕ | ∃ a b, Returns (f i) k a b} (d i)) (s : Finset ι) :
    IsGreatest {k : ℕ | ∃ a b, Returns (onSet s f) k a b} (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨default,default,.base le_rfl (by simp [onSet]) (by simp [onSet])⟩,?_⟩
    rintro k ⟨a,b,h⟩
    cases h with
    | base => exact le_rfl
    | step _ _ _ bad _ => simp [onSet] at bad
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh]
    have decomposition (x : ∀ j, α j) :
        onSet (insert i s) f x = both (f i) (onSet s f) (x i,x) := by
      apply Bool.eq_iff_iff.mpr
      simp [onSet,both]
    let stitch (p : α i × (∀ j, α j)) := Function.update p.2 i p.1
    have mono : Monotone stitch := by
      intro p q h j
      by_cases same : j=i
      · subst j
        simpa [stitch] using h.1
      · simpa [stitch,Function.update_of_ne same] using h.2 j
    have compatible (p : α i × (∀ j, α j)) :
        onSet (insert i s) f (stitch p) = both (f i) (onSet s f) p := by
      have retained : onSet s f (stitch p) = onSet s f p.2 := by
        apply Bool.eq_iff_iff.mpr
        simp only [onSet,decide_eq_true_eq]
        have unchanged (j) (mem : j ∈ s) : stitch p j = p.2 j :=
          Function.update_of_ne (ne_of_mem_of_not_mem mem fresh) _ _
        exact ⟨fun h j mem => unchanged j mem ▸ h j mem,
          fun h j mem => (unchanged j mem).symm ▸ h j mem⟩
      rw [decomposition]
      simp only [both,retained]
      simp [stitch]
    have product := greatest_product (maxima i) ih
    obtain ⟨a,b,path⟩ := product.1
    refine ⟨⟨_,_,path.map stitch mono compatible⟩,?_⟩
    rintro k ⟨u,v,path⟩
    exact product.2 ⟨_,_,path.map (fun x => (x i,x)) (fun _ _ h => ⟨h i,h⟩)
      (fun x => (decomposition x).symm)⟩

/-- Counts attained by ordinary fan-in-two circuits computing a Boolean predicate. -/
def counts {n : ℕ} (f : (Fin n → Bool) → Bool) : Set ℕ :=
  {k | ∃ C : Circuit, FanInTwo C ∧ notCount C = k ∧
    ∀ x, C.eval (List.ofFn x) = f x}

private theorem least_of_maximum {n d : ℕ} (f : (Fin n → Bool) → Bool)
    (maximum : IsGreatest {k : ℕ | ∃ a b, Returns f k a b} d) :
    IsLeast (counts f) (Nat.clog 2 (d+(if f ⊤ = true then 0 else 1)+1)) := by
  obtain ⟨⟨a,b,h⟩,cap⟩ := maximum
  obtain ⟨C,legal,upper,works⟩ := circuit_of_return_bound f (D := d) (fun p => cap ⟨_,_,p⟩)
  have lower (E : Circuit) (lg : FanInTwo E) (hw : ∀ x, E.eval (List.ofFn x) = f x) :
      Nat.clog 2 (d+(if f ⊤ = true then 0 else 1)+1) ≤ notCount E := by
    cases top : f ⊤ with
    | true =>
      simpa [top] using Nat.clog_le_of_le_pow (not_count h id monotone_id E lg hw)
    | false =>
      simpa [top] using Nat.clog_le_of_le_pow (not_count_with_last h le_top top id monotone_id E lg hw)
  exact ⟨⟨C,legal,le_antisymm upper (lower C legal works),works⟩,
    fun _ ⟨E,lg,eq,hw⟩ => eq ▸ lower E lg hw⟩

/-- Independent blocks may have any arities. The bijection specifies the circuit's
ordinary input wires, including their order. -/
noncomputable def conjunction {ι : Type*} [Fintype ι] {n : ι → ℕ} {N : ℕ}
    (wire : (Σ i, Fin (n i)) ≃ Fin N) (f : ∀ i, (Fin (n i) → Bool) → Bool)
    (x : Fin N → Bool) : Bool := onSet Finset.univ f (fun i j => x (wire ⟨i,j⟩))

/-- If any block never accepts, the whole conjunction has inversion count zero.
Otherwise the recovered-drop maxima add, with one final drop when at least one
block rejects its all-true input. -/
noncomputable def optimalCount {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (f : ∀ i, (Fin (n i) → Bool) → Bool) : ℕ := by
  classical
  exact if ∀ i, ∃ x, f i x = true then
    Nat.clog 2 ((∑ i, maximumRecovered (f i)) + (if ∀ i, f i ⊤ = true then 0 else 1) + 1)
  else 0

/-- Exact minimum NOT count for any finite family of independent Boolean
predicates, on disjoint wires of arbitrary sizes. -/
theorem exact_mixed {ι : Type*} [Fintype ι] {n : ι → ℕ} {N : ℕ}
    (wire : (Σ i, Fin (n i)) ≃ Fin N) (f : ∀ i, (Fin (n i) → Bool) → Bool) :
    IsLeast (counts (conjunction wire f)) (optimalCount f) := by
  classical
  by_cases yes : ∀ i, ∃ x, f i x = true
  · let blocks (x : Fin N → Bool) (i : ι) (j : Fin (n i)) := x (wire ⟨i,j⟩)
    let flatten (x : ∀ i, Fin (n i) → Bool) (k : Fin N) := x (wire.symm k).1 (wire.symm k).2
    have big := greatest_on f (fun i => maximumRecovered (f i)) (fun i => maximum_attained (f i) (yes i)) Finset.univ
    have right (x : ∀ i, Fin (n i) → Bool) : blocks (flatten x) = x := by
      funext i j
      exact congrArg (fun p : Σ i, Fin (n i) => x p.1 p.2) (wire.symm_apply_apply ⟨i,j⟩)
    have maximum : IsGreatest {k : ℕ | ∃ a b, Returns (conjunction wire f) k a b}
        (∑ i, maximumRecovered (f i)) := by
      obtain ⟨⟨a,b,hit⟩,cap⟩ := big
      refine ⟨⟨_,_,hit.map flatten (fun _ _ h k => h _ _) (fun x => ?_)⟩,?_⟩
      · exact congrArg (onSet Finset.univ f) (right x)
      · rintro k ⟨a,b,h⟩
        exact cap ⟨_,_,h.map blocks (fun _ _ xy i j => xy _) (fun _ => rfl)⟩
    have top : conjunction wire f ⊤ = true ↔ ∀ i, f i ⊤ = true := by
      have ones (i : ι) : (fun _ : Fin (n i) => true) = ⊤ := by funext j; simp
      simp [conjunction,onSet,ones]
    simpa only [optimalCount,ite_eq_left yes,top] using least_of_maximum _ maximum
  · have never (x : Fin N → Bool) : conjunction wire f x = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      simp only [conjunction,onSet,decide_eq_true_eq,Finset.mem_univ,true_implies] at all
      exact yes fun i => ⟨_,all i⟩
    obtain ⟨C,legal,upper,works⟩ := MarkovRank.circuit_of_rank (D := 0) (conjunction wire f)
      (fun _ => 0) monotone_const (fun _ => le_rfl) (fun x y _ accepts _ => by
        rw [never x] at accepts
        contradiction)
    simp only [optimalCount,ite_eq_right yes]
    exact ⟨⟨C,legal,Nat.eq_zero_of_le_zero (by simpa using upper),works⟩,fun _ _ => Nat.zero_le _⟩

/-- The block has exactly the prescribed number of true inputs. -/
def atWeight {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => x i = true).card = k)

private lemma weight_possible {n k : ℕ} :
    (∃ x : Fin n → Bool, atWeight k x = true) ↔ k ≤ n := by
  constructor
  · rintro ⟨x,hx⟩
    have h := (decide_eq_true_eq.mp hx : (Finset.univ.filter fun i => x i = true).card = k)
    rw [← h]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  · intro fit
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using fit)
    refine ⟨fun i => decide (i ∈ s),?_⟩
    simpa [atWeight] using hs

private lemma weight_maximum {n k : ℕ} (fit : k ≤ n) :
    maximumRecovered (atWeight (n := n) k) = 0 := by
  obtain ⟨a,b,h⟩ := (maximum_attained (atWeight k) (weight_possible.mpr fit)).1
  generalize maximumRecovered (atWeight (n := n) k) = d at h ⊢
  cases h with
  | base => rfl
  | @step j a u v w prior uv vw bad good =>
    let support (x : Fin n → Bool) := Finset.univ.filter fun i => x i = true
    have monotone : Monotone support := by
      intro x y xy i hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.le_iff_imp.mp (xy i) (Finset.mem_filter.mp hx).2⟩
    have ucard : (support u).card = k := decide_eq_true_eq.mp prior.last
    have wcard : (support _).card = k := decide_eq_true_eq.mp good
    have vcard := Finset.card_le_card (monotone uv)
    have vcard' := Finset.card_le_card (monotone vw)
    have yes : atWeight k v = true := decide_eq_true_eq.mpr (show (support v).card = k by omega)
    exact Bool.noConfusion (bad.symm.trans yes)

/-- Arbitrarily many disjoint exact-cardinality tests share one NOT gate.
Zero suffice when a target is impossible or every target equals its block size. -/
theorem exact_weights {ι : Type*} [Fintype ι] {n : ι → ℕ} {N : ℕ}
    (wire : (Σ i, Fin (n i)) ≃ Fin N) (k : ι → ℕ) :
    IsLeast (counts (conjunction wire (fun i => atWeight (k i))))
      (if (∀ i, k i ≤ n i) ∧ (∃ i, k i < n i) then 1 else 0) := by
  classical
  have check := exact_mixed wire (fun i => atWeight (k i))
  have sat : (∀ i, ∃ x : Fin (n i) → Bool, atWeight (k i) x = true) ↔ ∀ i, k i ≤ n i :=
    forall_congr' (fun _ => weight_possible)
  have top : (∀ i, atWeight (k i) (⊤ : Fin (n i) → Bool) = true) ↔ ∀ i, n i = k i := by
    simp [atWeight]
  by_cases fit : ∀ i, k i ≤ n i
  · have zero (i : ι) : maximumRecovered (atWeight (n := n i) (k i)) = 0 := weight_maximum (fit i)
    by_cases strict : ∃ i, k i < n i
    · have neq : ¬ ∀ i, n i = k i := by
        obtain ⟨i,hi⟩ := strict
        intro eq
        exact hi.ne (eq i).symm
      simpa [optimalCount,sat,fit,zero,top,strict,neq,show Nat.clog 2 2 = 1 by decide] using check
    · have eq (i) : n i = k i := (le_of_not_gt (fun h => strict ⟨i,h⟩)).antisymm (fit i)
      simpa [optimalCount,sat,fit,zero,top,strict,eq] using check
  · simpa [optimalCount,sat,fit] using check

#print axioms greatest_product
#print axioms greatest_on
#print axioms exact_mixed
#print axioms exact_weights

end PEqualNP.Methods.MixedInversionComplexity
