import PEqualNP.Library.MonotoneTensorSlices
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Diagonal restrictions of tensors supported by monotone circuits

A weighted diagonal of order at least two needs one slice per nonzero entry.
Combined with coordinate slices, this turns any local linear restriction to
a diagonal into a lower bound on the number of binary OR gates.
-/

namespace PEqualNP.MonotoneTensorDiagonal
open Finset Submodule
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneInputCertificate MonotoneTensorSlices

variable {K : Type*} [Field K] {n : Nat}

private noncomputable def pivots {S : Type*} (order : Fin n → Fin n) (column : Fin n → S → K) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun j => column j ∉ span K (column '' {x | order x < order j}))

private theorem pivot_card {S : Type*} [Fintype S] (order : Fin n → Fin n)
    (inj : Function.Injective order) (column : Fin n → S → K) :
    (pivots order column).card ≤ Fintype.card S := by
  classical
  have independent (s : Finset (Fin n)) : s ⊆ pivots order column →
      LinearIndepOn K column (s : Set (Fin n)) := by
    induction s using Finset.induction_on_max_value order with
    | empty => simp
    | insert a s fresh largest ih =>
      intro sub
      have pa := (mem_filter.mp (sub (mem_insert_self a s))).2
      have hs := ih (fun _ h => sub (mem_insert_of_mem h))
      rw [coe_insert]
      apply hs.insert
      have earlier : (s : Set (Fin n)) ⊆ {x | order x < order a} := by
        intro x hx
        exact lt_of_le_of_ne (largest x hx) fun eq => fresh (inj eq ▸ hx)
      intro dep
      exact pa (Submodule.span_mono (Set.image_mono earlier) dep)
  have h := independent (pivots order column) (fun _ hx => hx)
  change LinearIndependent K (fun j : ↥(pivots order column) => column j.val) at h
  simpa only [Fintype.card_coe,Module.finrank_pi] using h.fintype_card_le_finrank

/-- Away from a pivot, a linear relation annihilates all single-site factors,
takes value one at the chosen coordinate and vanishes at later coordinates. -/
private theorem annihilator {S : Type*} (order : Fin n → Fin n)
    (column : Fin n → S → K) (j : Fin n) (off : j ∉ pivots order column) :
    ∃ w : Fin n → K, w j = 1 ∧ (∀ x, order j < order x → w x = 0) ∧
      ∀ s, (∑ x, w x * column x s) = 0 := by
  classical
  let prior := univ.filter fun x => order x < order j
  have mem : column j ∈ span K (column '' (prior : Set (Fin n))) := by
    have pr : (prior : Set (Fin n)) = {x | order x < order j} := by ext x; simp [prior]
    rw [pr]
    by_contra h
    exact off (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨c,eq⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp mem
  let w (x : Fin n) := (if x = j then (1 : K) else 0) - (if x ∈ prior then c x else 0)
  refine ⟨w,by simp [w,prior],?_,?_⟩
  · intro x after
    have ne : x ≠ j := fun e => (lt_irrefl _ (e ▸ after))
    simp [w,prior,ne,not_lt_of_gt after]
  · intro s
    have coord : (∑ x ∈ prior, c x * column x s) = column j s := by
      simpa using congrFun eq s
    simp only [w,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul]
    rw [sum_ite_eq' univ j,ite_eq_left (mem_univ _)]
    rw [←sum_filter]
    simp [coord]

/-- A diagonal with coefficient `weight j` at the constant tuple `j`. -/
noncomputable def diagonal {ι : Type*} [Fintype ι] (weight : Fin n → K) (x : ι → Fin n) : K := by
  classical exact ∑ j, if x = fun _ => j then weight j else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem contract_diagonal (weight : Fin n → K) (μ : ι → Fin n → K) :
    localMap (fun i (_ : Unit) x => μ i x) (diagonal weight) (fun _ => ()) =
      ∑ j, (∏ i, μ i j) * weight j := by
  classical
  unfold localMap diagonal
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [mul_ite,mul_zero]
  simp

/-- A decomposition of a nonzero-weight diagonal needs at least its length in
slices. Two sites are enough; the field may have any characteristic. -/
theorem diagonal_le_slice_bound (left right : ι) (different : right ≠ left)
    (weight : Fin n → K) (nz : ∀ j, weight j ≠ 0) {b : Nat}
    (bound : HasSliceRankAtMost (diagonal (ι := ι) weight) b) : n ≤ b := by
  classical
  obtain ⟨d,cap,pieces,expansion⟩ := bound
  suffices n ≤ d by omega
  by_contra! small
  let group (i : ι) := univ.filter fun q : Fin d => (pieces q).site = i
  let col (i : ι) (a : Fin n) (q : ↥(group i)) : K := (pieces q.val).factor a
  let order (i : ι) (a : Fin n) : Fin n := if i = left then a.rev else a
  have injective (i : ι) : Function.Injective (order i) := by
    by_cases h : i = left
    · simpa [order,h] using (Fin.rev_injective (n := n))
    · intro x y eq
      simpa [order,h] using eq
  let bad (i : ι) := pivots (order i) (col i)
  have sizes : (∑ i : ι, (group i).card) = d := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin d))) (t := (univ : Finset ι))
      (f := fun q => (pieces q).site) (by intro q _; exact mem_univ _)
    simpa [group] using h.symm
  have few : (univ.biUnion bad).card < (univ : Finset (Fin n)).card := by
    calc
      _ ≤ ∑ i, (bad i).card := card_biUnion_le
      _ ≤ ∑ i, (group i).card := sum_le_sum fun i _ => by
        simpa [bad] using pivot_card (order i) (injective i) (col i)
      _ = d := sizes
      _ < _ := by simpa using small
  obtain ⟨j,_,outside⟩ := exists_mem_notMem_of_card_lt_card few
  have free (i : ι) : j ∉ pivots (order i) (col i) :=
    fun h => outside (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  choose μ one later orthogonal using fun i => annihilator (order i) (col i) j (free i)
  have kills (q : Fin d) : (∑ x, μ (pieces q).site x * (pieces q).factor x) = 0 :=
    orthogonal (pieces q).site ⟨q,by simp [group]⟩
  let L := fun i (_ : Unit) (x : Fin n) => μ i x
  have vanishes : localMap L (diagonal weight) (fun _ => ()) = 0 := by
    unfold localMap
    simp_rw [expansion,Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro q _
    change localMap L (pieces q).eval (fun _ => ()) = 0
    rw [localMap_slice]
    change (∑ a, μ (pieces q).site a * (pieces q).factor a) * _ = 0
    rw [kills,zero_mul]
  have off (x : Fin n) (ne : x ≠ j) : (∏ i, μ i x) = 0 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · apply prod_eq_zero (mem_univ left)
      apply later
      simpa [order] using (Fin.rev_lt_rev.mpr lt)
    · apply prod_eq_zero (mem_univ right)
      apply later
      simpa [order,different] using gt
  rw [show localMap L (diagonal weight) (fun _ => ()) = ∑ a, (∏ i, μ i a) * weight a from
    contract_diagonal weight μ, Fintype.sum_eq_single j (fun x h => by rw [off x h,zero_mul])] at vanishes
  simp [one,nz j] at vanishes

/-- Each diagonal entry contributes one slice at any chosen site. -/
theorem diagonal_upper (site : ι) (weight : Fin n → K) :
    HasSliceRankAtMost (diagonal (ι := ι) weight) n := by
  classical
  let piece (j : Fin n) : Slice (fun _ : ι => Fin n) K :=
    ⟨site,fun a => if a = j then weight j else 0,
      fun other => if ∀ i, other i = j then 1 else 0⟩
  refine ⟨n,le_rfl,piece,?_⟩
  intro x
  unfold diagonal
  apply sum_congr rfl
  intro j _
  by_cases equal : x = fun _ => j
  · subst x
    simp [piece,Slice.eval]
  · have mismatch : x site ≠ j ∨ ¬ ∀ i : {i : ι // i ≠ site}, x i.val = j := by
      by_contra! h
      apply equal
      funext i
      by_cases same : i = site
      · subst i; exact h.1
      · exact h.2 ⟨i,same⟩
    change (if x = fun _ => j then weight j else 0) =
      (if x site = j then weight j else 0) * (if ∀ i : {i : ι // i ≠ site}, x i.val = j then 1 else 0)
    rw [ite_eq_right equal]
    rcases mismatch with h | h <;> simp only [ite_eq_right h,zero_mul,mul_zero]

/-- The slice rank of a weighted diagonal equals the number of entries when
all diagonal weights are nonzero. -/
theorem diagonal_slice_bound_iff (left right : ι) (different : right ≠ left)
    (weight : Fin n → K) (nz : ∀ j, weight j ≠ 0) (b : Nat) :
    HasSliceRankAtMost (diagonal (ι := ι) weight) b ↔ n ≤ b := by
  constructor
  · exact diagonal_le_slice_bound left right different weight nz
  · intro le
    obtain ⟨d,cap,slices,eq⟩ := diagonal_upper left weight
    exact ⟨d,cap.trans le,slices,eq⟩

/-- A diagonal obtained after an independent linear map at each site gives a
lower bound on the number of OR gates of the original one-hot circuit. -/
theorem diagonal_restriction_or_bound {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {w : Nat} (wire : Fin w → Sigma X) (A : ((i : ι) → X i) → Bool)
    (T : ((i : ι) → X i) → K) (supp : ∀ x, T x ≠ 0 → A x = true)
    (anchor : (i : ι) → X i) (zero : A anchor = false)
    (C : Circuit) (mono : Monotone2 C) (rep : ∀ x, C.eval (siteInput wire x) = A x)
    (left right : ι) (different : right ≠ left) (weight : Fin n → K) (nz : ∀ j, weight j ≠ 0)
    (L : (i : ι) → Fin n → X i → K) (restricts : localMap L T = diagonal weight) :
    n ≤ gateCount true C + 1 := by
  apply diagonal_le_slice_bound left right different weight nz
  rw [←restricts]
  exact local_slice_rank_or_bound wire A T supp anchor zero C mono rep L

omit [DecidableEq ι] in
private theorem diagonal_at (site : ι) (weight : Fin n → K) (x : ι → Fin n) :
    diagonal weight x = if x = fun _ => x site then weight (x site) else 0 := by
  classical
  unfold diagonal
  apply Fintype.sum_eq_single (x site)
  intro a ne
  have off : x ≠ fun _ => a := fun h => ne (congrFun h site).symm
  rw [ite_eq_right off]

/-- An accepted matching supplies a supported coefficient tensor and explicit
coordinate projections onto a diagonal, over any field. -/
theorem diagonal_of_matching {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (A : ((i : ι) → X i) → Bool) (sample : Fin n → (i : ι) → X i)
    (hit : ∀ j, A (sample j) = true) (separate : ∀ i, Function.Injective (fun j => sample j i))
    (weight : Fin n → K) :
    ∃ T : ((i : ι) → X i) → K, (∀ x, T x ≠ 0 → A x = true) ∧
      ∃ L : (i : ι) → Fin n → X i → K, localMap L T = diagonal weight := by
  classical
  let T (x : (i : ι) → X i) := ∑ j, if x = sample j then weight j else 0
  let L (i : ι) (j : Fin n) (a : X i) : K := if a = sample j i then 1 else 0
  refine ⟨T,?_,L,?_⟩
  · intro x nz
    by_contra bad
    apply nz
    apply sum_eq_zero
    intro j _
    exact ite_eq_right (fun (eq : x = sample j) => bad (eq ▸ hit j))
  · funext y
    let point (i : ι) := sample (y i) i
    have select : localMap L T y = T point := by
      unfold localMap
      rw [Fintype.sum_eq_single point]
      · simp [L,point]
      · intro a ne
        obtain ⟨i,off⟩ : ∃ i, a i ≠ point i := Function.ne_iff.mp ne
        rw [prod_eq_zero (mem_univ i) (show L i (y i) (a i) = 0 from ite_eq_right off),zero_mul]
    rw [select]
    apply sum_congr rfl
    intro j _
    have same : point = sample j ↔ y = fun _ => j := by
      constructor
      · intro eq
        funext i
        exact separate i (congrFun eq i)
      · rintro rfl
        rfl
    simp only [same]

#print axioms diagonal_of_matching

section Products
variable {F : Type*} [Fintype F] [DecidableEq F]
variable {X : F → ι → Type*} [∀ f i, Fintype (X f i)]

/-- An independent restriction in each factor induces a restriction of their
product when corresponding sites are grouped. -/
theorem localMap_product {Y : F → ι → Type*}
    (L : (f : F) → (i : ι) → Y f i → X f i → K)
    (T : (f : F) → ((i : ι) → X f i) → K) (y : (i : ι) → (f : F) → Y f i) :
    localMap (X := fun i => (f : F) → X f i) (Y := fun i => (f : F) → Y f i)
      (fun i b x => ∏ f, L f i (b f) (x f))
      (fun x => ∏ f, T f (fun i => x i f)) y =
      ∏ f, localMap (L f) (T f) (fun i => y i f) := by
  classical
  let term (f : F) (x : (i : ι) → X f i) := (∏ i, L f i (y i f) (x i)) * T f x
  calc
    _ = ∑ x : (i : ι) → (f : F) → X f i, ∏ f, term f (fun i => x i f) := by
      unfold localMap
      apply sum_congr rfl
      intro x _
      rw [prod_comm,←prod_mul_distrib]
    _ = ∑ x : (f : F) → (i : ι) → X f i, ∏ f, term f (x f) :=
      (Equiv.piComm (fun i f => X f i)).sum_comp (fun x => ∏ f, term f (x f))
    _ = _ := (Fintype.prod_sum term).symm

/-- Tensoring witnessed diagonals multiplies their lengths and preserves
every nonzero weight. The product coefficient tensor has this diagonal
as a local linear restriction. -/
theorem product_diagonal_restriction (site : ι) (size : F → Nat)
    (T : (f : F) → ((i : ι) → X f i) → K) (weight : (f : F) → Fin (size f) → K)
    (nz : ∀ f j, weight f j ≠ 0) (L : (f : F) → (i : ι) → Fin (size f) → X f i → K)
    (individual : ∀ f, localMap (L f) (T f) = diagonal (weight f)) :
    ∃ weight' : Fin (∏ f, size f) → K, (∀ j, weight' j ≠ 0) ∧
      ∃ L' : (i : ι) → Fin (∏ f, size f) → ((f : F) → X f i) → K,
        localMap L' (fun x => ∏ f, T f (fun i => x i f)) = diagonal weight' := by
  classical
  let code : Fin (∏ f, size f) ≃ ((f : F) → Fin (size f)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm
  let common (j : Fin (∏ f, size f)) := ∏ f, weight f (code j f)
  let maps (i : ι) (b : Fin (∏ f, size f)) (x : (f : F) → X f i) := ∏ f, L f i (code b f) (x f)
  refine ⟨common,(fun j => Finset.prod_ne_zero_iff.mpr fun f _ => nz f (code j f)),maps,?_⟩
  funext y
  have eq := localMap_product L T (y := fun i f => code (y i) f)
  change localMap maps (fun x => ∏ f, T f (fun i => x i f)) y = _ at eq
  rw [eq]
  simp_rw [individual,diagonal_at site]
  by_cases constant : y = fun _ => y site
  · have flat (f : F) : (fun i => code (y i) f) = fun _ => code (y site) f := by
      funext i
      rw [show y i = y site from congrFun constant i]
    rw [ite_eq_left constant]
    change _ = ∏ f, weight f (code (y site) f)
    apply prod_congr rfl
    intro f _
    rw [ite_eq_left (flat f)]
  · have missing : ∃ f, (fun i => code (y i) f) ≠ fun _ => code (y site) f := by
      by_contra! h
      apply constant
      funext i
      apply code.injective
      funext f
      exact congrFun (h f) i
    obtain ⟨f,off⟩ := missing
    rw [ite_eq_right constant]
    exact prod_eq_zero (mem_univ f) (ite_eq_right off)

/-- The OR-gate bound multiplies the lengths of diagonal restrictions in
independent factors. The circuit accepts the conjunction on grouped sites. -/
theorem product_diagonal_or_bound [∀ f i, DecidableEq (X f i)]
    {w : Nat} (wire : Fin w → Sigma (fun i => (f : F) → X f i))
    (A : (f : F) → ((i : ι) → X f i) → Bool) (T : (f : F) → ((i : ι) → X f i) → K)
    (supp : ∀ f x, T f x ≠ 0 → A f x = true) (anchor : (i : ι) → (f : F) → X f i)
    (rejected : ∃ f, A f (fun i => anchor i f) = false)
    (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = decide (∀ f, A f (fun i => x i f) = true))
    (left right : ι) (different : right ≠ left) (size : F → Nat)
    (weight : (f : F) → Fin (size f) → K) (nz : ∀ f j, weight f j ≠ 0)
    (L : (f : F) → (i : ι) → Fin (size f) → X f i → K)
    (individual : ∀ f, localMap (L f) (T f) = diagonal (weight f)) :
    (∏ f, size f) ≤ gateCount true C + 1 := by
  classical
  let joint (x : (i : ι) → (f : F) → X f i) := decide (∀ f, A f (fun i => x i f) = true)
  have off : joint anchor = false := by
    obtain ⟨f,no⟩ := rejected
    exact decide_eq_false fun yes => Bool.false_ne_true (no.symm.trans (yes f))
  obtain ⟨weights,allNZ,maps,acts⟩ := product_diagonal_restriction left size T weight nz L individual
  apply diagonal_restriction_or_bound wire joint _ _ anchor off C mono rep left right different weights allNZ maps acts
  intro x nonzero
  exact decide_eq_true fun f => supp f _ (Finset.prod_ne_zero_iff.mp nonzero f (mem_univ _))

end Products
#print axioms diagonal_slice_bound_iff
#print axioms diagonal_restriction_or_bound
#print axioms localMap_product
#print axioms product_diagonal_restriction
#print axioms product_diagonal_or_bound
end PEqualNP.MonotoneTensorDiagonal
