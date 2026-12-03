import PEqualNP.Library.MonotoneInputCertificate

/-!
# Coordinate slices from a monotone circuit

A site selects one symbol. Each input wire tests equality to a single
site-symbol pair. At a rejected tuple, a circuit with `k` OR gates supplies
at most `k + 1` coordinate hyperplanes covering every accepted tuple.
Every coefficient tensor supported on those tuples admits a slice
decomposition of this size. Alphabets may differ from site to site.
-/

namespace PEqualNP.MonotoneTensorSlices
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneInputCertificate
open Finset

variable {ι : Type*} {X : ι → Type*} {K : Type*} {n : Nat}

abbrev Others (X : ι → Type*) (i : ι) := (j : {j : ι // j ≠ i}) → X j.val

/-- A single-site test for each input wire, in circuit input order. -/
def siteInput [∀ i, DecidableEq (X i)] (wire : Fin n → Sigma X) (x : (i : ι) → X i) : List Bool :=
  List.ofFn fun j => decide (x (wire j).1 = (wire j).2)

private theorem siteInput_bit [∀ i, DecidableEq (X i)] (wire : Fin n → Sigma X)
    (x : (i : ι) → X i) (k : Nat) :
    (siteInput wire x).getD k false = true ↔ ∃ j : Fin n, j.val = k ∧ x (wire j).1 = (wire j).2 := by
  by_cases h : k < n
  · rw [List.getD_eq_getElem _ _ (by simpa [siteInput] using h)]
    simp only [siteInput,List.getElem_ofFn,decide_eq_true_eq]
    exact ⟨fun yes => ⟨⟨k,h⟩,rfl,yes⟩,fun ⟨j,eq,yes⟩ => (show j = ⟨k,h⟩ from Fin.ext eq) ▸ yes⟩
  · rw [List.getD_eq_default _ _ (by simpa [siteInput] using Nat.le_of_not_gt h)]
    constructor
    · intro impossible; contradiction
    · rintro ⟨j,rfl,_⟩; exact False.elim (h j.isLt)

/-- The chosen site-symbol pairs avoid the anchor and cover all accepted tuples. -/
theorem site_coordinate_cover [∀ i, DecidableEq (X i)] (wire : Fin n → Sigma X)
    (A : ((i : ι) → X i) → Bool) (anchor : (i : ι) → X i) (zero : A anchor = false)
    (C : Circuit) (mono : Monotone2 C) (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    ∃ S : Finset (Sigma X), S.card ≤ gateCount true C + 1 ∧
      (∀ z ∈ S, anchor z.1 ≠ z.2) ∧ ∀ x, A x = true → ∃ z ∈ S, x z.1 = z.2 := by
  classical
  obtain ⟨used,cost,off,cover⟩ := input_certificate C mono (siteInput wire) n (by simp [siteInput])
    anchor false ((rep anchor).trans zero)
  let picks : Finset (Fin n) := univ.filter fun j => j.val ∈ used
  have size : picks.card ≤ used.card := card_le_card_of_injOn Fin.val
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ e => Fin.ext e)
  refine ⟨picks.image wire,card_image_le.trans (size.trans cost),?_,?_⟩
  · intro z h hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have active := (siteInput_bit wire anchor j.val).mpr ⟨j,rfl,hit⟩
    rw [off j.val (mem_filter.mp hj).2] at active
    contradiction
  · intro x yes
    have ne := Bool.not_eq_false _ |>.mpr ((rep x).trans yes)
    obtain ⟨k,hk,hit⟩ := cover x ne
    obtain ⟨j,eq,on⟩ := (siteInput_bit wire x k).mp (Bool.not_eq_false _ |>.mp hit)
    exact ⟨wire j,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,eq ▸ hk⟩),on⟩

/-- Accepted tuples with pairwise distinct symbols at every site give an
OR lower bound, for any number of sites and any input-wire enumeration. -/
theorem site_matching_or_bound {J : Type*} [Fintype J] [∀ i, DecidableEq (X i)]
    (wire : Fin n → Sigma X) (A : ((i : ι) → X i) → Bool)
    (anchor : (i : ι) → X i) (zero : A anchor = false)
    (sample : J → (i : ι) → X i) (hit : ∀ j, A (sample j) = true)
    (separate : ∀ i, Function.Injective fun j => sample j i)
    (C : Circuit) (mono : Monotone2 C) (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    Fintype.card J ≤ gateCount true C + 1 := by
  classical
  obtain ⟨S,budget,_,cover⟩ := site_coordinate_cover wire A anchor zero C mono rep
  have tagged (j : J) : ∃ z : ↥S, sample j z.val.1 = z.val.2 := by
    obtain ⟨z,hz,eq⟩ := cover (sample j) (hit j)
    exact ⟨⟨z,hz⟩,eq⟩
  choose mark value using tagged
  have injective : Function.Injective mark := by
    intro a b eq
    exact separate (mark a).val.1 ((value a).trans (eq ▸ (value b).symm))
  exact (Fintype.card_coe S ▸ Fintype.card_le_of_injective mark injective).trans budget

/-- Group the symbols of independent factors at each site. A matching in
each factor gives a multiplicative lower bound on the OR count plus one. -/
theorem product_site_matching_or_bound {F : Type*} [Fintype F] [DecidableEq F]
    {Z : F → ι → Type*} [∀ f i, DecidableEq (Z f i)] {J : F → Type*} [∀ f, Fintype (J f)]
    (wire : Fin n → (i : ι) × ((f : F) → Z f i)) (A : (f : F) → ((i : ι) → Z f i) → Bool)
    (anchor : (i : ι) → (f : F) → Z f i)
    (zero : ∃ f, A f (fun i => anchor i f) = false)
    (sample : (f : F) → J f → (i : ι) → Z f i) (hit : ∀ f j, A f (sample f j) = true)
    (separate : ∀ f i, Function.Injective fun j => sample f j i)
    (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = decide (∀ f, A f (fun i => x i f) = true)) :
    (∏ f, Fintype.card (J f)) ≤ gateCount true C + 1 := by
  classical
  let joint (x : (i : ι) → (f : F) → Z f i) := decide (∀ f, A f (fun i => x i f) = true)
  have off : joint anchor = false := by
    obtain ⟨f,bad⟩ := zero
    simp only [joint,decide_eq_false_iff_not]
    intro every
    exact Bool.false_ne_true (bad.symm.trans (every f))
  let points (j : (f : F) → J f) (i : ι) (f : F) := sample f (j f) i
  have on (j : (f : F) → J f) : joint (points j) = true := decide_eq_true (fun f => hit f (j f))
  have injective (i : ι) : Function.Injective fun j => points j i := by
    intro a b eq
    funext f
    exact separate f i (congrFun eq f)
  simpa only [Fintype.card_pi] using site_matching_or_bound wire joint anchor off points on injective C mono rep

#print axioms site_matching_or_bound
#print axioms product_site_matching_or_bound

private noncomputable def restore (i : ι) (v : X i) (other : Others X i) : (j : ι) → X j := by
  classical
  exact fun j => if h : j = i then h.symm ▸ v else other ⟨j,h⟩

private theorem restore_self {i : ι} {v : X i} (x : (j : ι) → X j) (atSite : x i = v) :
    restore i v (fun j => x j.val) = x := by
  subst v
  funext j
  by_cases h : j = i
  · subst j; simp [restore]
  · simp [restore,h]

/-- A coordinate slice is an indicator of one symbol times a function of
all the other sites. The chosen coordinates work for every coefficient tensor
supported on the same accepted tuples. -/
theorem supported_coordinate_slices [∀ i, DecidableEq (X i)] [AddCommMonoid K]
    (wire : Fin n → Sigma X) (A : ((i : ι) → X i) → Bool)
    (anchor : (i : ι) → X i) (zero : A anchor = false) (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    ∃ S : Finset (Sigma X), S.card ≤ gateCount true C + 1 ∧
      ∀ T : ((i : ι) → X i) → K, (∀ x, T x ≠ 0 → A x = true) →
      ∃ coefficient : (z : ↥S) → Others X z.val.1 → K, ∀ x,
        T x = ∑ z : ↥S, if x z.val.1 = z.val.2 then coefficient z (fun j => x j.val) else 0 := by
  classical
  obtain ⟨S,bound,_,cover⟩ := site_coordinate_cover wire A anchor zero C mono rep
  refine ⟨S,bound,?_⟩
  intro T supp
  have offered (x : (i : ι) → X i) (hx : A x = true) : ∃ z : ↥S, x z.val.1 = z.val.2 := by
    obtain ⟨z,hz,eq⟩ := cover x hx
    exact ⟨⟨z,hz⟩,eq⟩
  let tag (x : (i : ι) → X i) (hx : A x = true) := (offered x hx).choose
  let part (z : ↥S) (x : (i : ι) → X i) := if h : A x = true then if tag x h = z then T x else 0 else 0
  have on (x : (i : ι) → X i) (hx : A x = true) : x (tag x hx).val.1 = (tag x hx).val.2 :=
    (offered x hx).choose_spec
  have pieces (x : (i : ι) → X i) : T x = ∑ z : ↥S, part z x := by
    by_cases hx : A x = true
    · rw [Fintype.sum_eq_single (tag x hx) (fun z ne => by simp [part,hx,Ne.symm ne])]
      simp [part,hx]
    · have vanishes : T x = 0 := by by_contra nz; exact hx (supp x nz)
      simp [part,hx,vanishes]
  refine ⟨fun z other => part z (restore z.val.1 z.val.2 other),?_⟩
  intro x
  refine (pieces x).trans (sum_congr rfl ?_)
  intro z _
  by_cases atSite : x z.val.1 = z.val.2
  · simp [atSite,restore_self x atSite]
  · have missing (hx : A x = true) : tag x hx ≠ z := fun eq => atSite (eq ▸ on x hx)
    by_cases hx : A x = true <;> simp [part,atSite,hx,missing]

/-- A usual tensor slice factors into a single-site vector and a coefficient
tensor on the complementary sites. -/
structure Slice (X : ι → Type*) (K : Type*) where
  site : ι
  factor : X site → K
  coefficient : Others X site → K

def Slice.eval [Mul K] (s : Slice X K) (x : (i : ι) → X i) : K :=
  s.factor (x s.site) * s.coefficient (fun j => x j.val)

/-- An explicit decomposition witnessing an upper bound on slice rank. -/
def HasSliceRankAtMost [Semiring K] (T : ((i : ι) → X i) → K) (bound : Nat) : Prop :=
  ∃ d ≤ bound, ∃ slices : Fin d → Slice X K, ∀ x, T x = ∑ j, (slices j).eval x

theorem supported_slice_rank_or_bound [∀ i, DecidableEq (X i)] [Semiring K]
    (wire : Fin n → Sigma X) (A : ((i : ι) → X i) → Bool) (T : ((i : ι) → X i) → K)
    (supp : ∀ x, T x ≠ 0 → A x = true) (anchor : (i : ι) → X i) (zero : A anchor = false)
    (C : Circuit) (mono : Monotone2 C) (rep : ∀ x, C.eval (siteInput wire x) = A x) :
    HasSliceRankAtMost T (gateCount true C + 1) := by
  classical
  obtain ⟨S,bound,works⟩ := supported_coordinate_slices (K := K) wire A anchor zero C mono rep
  obtain ⟨coeff,eq⟩ := works T supp
  let slices (z : ↥S) : Slice X K := ⟨z.val.1,fun v => if v = z.val.2 then 1 else 0,coeff z⟩
  let order : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card,bound,slices ∘ order,?_⟩
  intro x
  rw [show (∑ j, ((slices ∘ order) j).eval x) = ∑ z : ↥S, (slices z).eval x from order.sum_comp (fun z => (slices z).eval x)]
  apply (eq x).trans
  apply sum_congr rfl
  intro z _
  by_cases h : x z.val.1 = z.val.2 <;> simp [Slice.eval,slices,h]

section LocalMaps
variable {Y : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [CommSemiring K]

/-- Apply a matrix independently at each tensor site. Input and output
alphabets may have different sizes. -/
def localMap (L : (i : ι) → Y i → X i → K) (T : ((i : ι) → X i) → K)
    (y : (i : ι) → Y i) : K :=
  ∑ x : (i : ι) → X i, (∏ i, L i (y i) (x i)) * T x

def Slice.localMap (L : (i : ι) → Y i → X i → K) (s : Slice X K) : Slice Y K where
  site := s.site
  factor := fun b => ∑ a, L s.site b a * s.factor a
  coefficient := fun y => ∑ x : Others X s.site,
    (∏ i : {i : ι // i ≠ s.site}, L i.val (y i) (x i)) * s.coefficient x

theorem localMap_slice (L : (i : ι) → Y i → X i → K) (s : Slice X K) (y : (i : ι) → Y i) :
    localMap L s.eval y = (s.localMap L).eval y := by
  let F (a : X s.site) := L s.site (y s.site) a * s.factor a
  let G (a : Others X s.site) := (∏ i : {i : ι // i ≠ s.site}, L i.val (y i.val) (a i)) * s.coefficient a
  calc
    localMap L s.eval y = ∑ x : (i : ι) → X i, F (x s.site) * G (fun i => x i.val) := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i => L i (y i) (x i)) s.site]
      dsimp only [F,G,Slice.eval]
      ac_rfl
    _ = ∑ p : X s.site × Others X s.site, F p.1 * G p.2 :=
      (Equiv.piSplitAt s.site X).sum_comp (fun p => F p.1 * G p.2)
    _ = (∑ a, F a) * ∑ a, G a := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = (s.localMap L).eval y := rfl

/-- Applying arbitrary local matrices preserves a supplied slice-rank bound. -/
theorem localMap_preserves_bound (L : (i : ι) → Y i → X i → K) (T : ((i : ι) → X i) → K) {d : Nat}
    (bound : HasSliceRankAtMost T d) : HasSliceRankAtMost (localMap L T) d := by
  obtain ⟨m,le,slices,parts⟩ := bound
  refine ⟨m,le,fun j => (slices j).localMap L,?_⟩
  intro y
  unfold localMap
  simp_rw [parts,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => localMap_slice L (slices j) y

/-- Every tensor obtained by local restriction from the supported coefficient
tensor has slice rank at most one plus the original circuit's OR count. -/
theorem local_slice_rank_or_bound [∀ i, DecidableEq (X i)]
    (wire : Fin n → Sigma X) (A : ((i : ι) → X i) → Bool) (T : ((i : ι) → X i) → K)
    (supp : ∀ x, T x ≠ 0 → A x = true) (anchor : (i : ι) → X i) (zero : A anchor = false)
    (C : Circuit) (mono : Monotone2 C) (rep : ∀ x, C.eval (siteInput wire x) = A x)
    (L : (i : ι) → Y i → X i → K) : HasSliceRankAtMost (localMap L T) (gateCount true C + 1) :=
  localMap_preserves_bound L T (supported_slice_rank_or_bound wire A T supp anchor zero C mono rep)

end LocalMaps

#print axioms localMap_slice
#print axioms localMap_preserves_bound
#print axioms local_slice_rank_or_bound
#print axioms site_coordinate_cover
#print axioms supported_coordinate_slices
#print axioms supported_slice_rank_or_bound
end PEqualNP.MonotoneTensorSlices
