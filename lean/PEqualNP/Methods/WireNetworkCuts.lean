import PEqualNP.Methods.WeightedCutCapacity

/-! A finite tensor network places one local tensor at each vertex. Each edge
carries a finite binary label. Summing the internal labels on each side of a
cut constructs the linear factorization through the crossing edge labels. -/

namespace PEqualNP.Methods.WireNetworkCuts

open PEqualNP.DiagonalRestriction

variable {V E X K : Type*}

def incident (ends : E → V × V) (v : V) (e : E) : Prop := (ends e).1 = v ∨ (ends e).2 = v

def crosses (ends : E → V × V) (side : V → Bool) (e : E) : Bool :=
  side (ends e).1 != side (ends e).2

abbrev EdgeState (bits : E → ℕ) := (e : E) → Fin (2 ^ bits e)

abbrev LocalTensor (ends : E → V × V) (bits : E → ℕ) (X K : Type*) :=
  (v : V) → X → ((e : {e // incident ends v e}) → Fin (2 ^ bits e.val)) → K

/-- The coefficient for one physical index at every vertex. -/
def contract [Fintype V] [Fintype E] [DecidableEq E] [Field K]
    (ends : E → V × V) (bits : E → ℕ) (localTensor : LocalTensor ends bits X K)
    (physical : V → X) : K :=
  ∑ state : EdgeState bits, ∏ v, localTensor v (physical v) (fun e => state e.val)

private abbrev Boundary (ends : E → V × V) (side : V → Bool) := {e // crosses ends side e = true}
private abbrev Inside (ends : E → V × V) (side : V → Bool) := {e // ¬ crosses ends side e = true}
private abbrev Interior (ends : E → V × V) (side : V → Bool) (b : Bool) :=
  {e : Inside ends side // side (ends e.val).1 = b}

private abbrev BoundaryState (ends : E → V × V) (side : V → Bool) (bits : E → ℕ) :=
  (e : Boundary ends side) → Fin (2^bits e.val)
private abbrev InteriorState (ends : E → V × V) (side : V → Bool) (bits : E → ℕ) (b : Bool) :=
  (e : Interior ends side b) → Fin (2^bits e.val.val)

private def joinState {ends : E → V × V} {side : V → Bool} {bits : E → ℕ}
    (z : BoundaryState ends side bits) (l : InteriorState ends side bits true)
    (r : InteriorState ends side bits false) (e : E) : Fin (2^bits e) :=
  if hc : crosses ends side e = true then z ⟨e,hc⟩ else
    if hl : side (ends e).1 = true then l ⟨⟨e,hc⟩,hl⟩
    else r ⟨⟨e,hc⟩,Bool.eq_false_iff.mpr hl⟩

private def splitState (ends : E → V × V) (side : V → Bool) (bits : E → ℕ) :
    EdgeState bits ≃ BoundaryState ends side bits ×
      (InteriorState ends side bits true × InteriorState ends side bits false) where
  toFun full := (fun e => full e.val, fun e => full e.val.val, fun e => full e.val.val)
  invFun p := joinState p.1 p.2.1 p.2.2
  left_inv full := by
    funext e
    change joinState (fun k => full k.val) (fun k => full k.val.val) (fun k => full k.val.val) e = full e
    unfold joinState
    split <;> first | rfl | split <;> rfl
  right_inv p := by
    obtain ⟨z,l,r⟩ := p
    apply Prod.ext
    · funext e
      simp [joinState,e.property]
    · apply Prod.ext
      · funext e
        simp [joinState,e.val.property,e.property]
      · funext e
        simp [joinState,e.val.property,e.property]

private theorem side_at {ends : E → V × V} {side : V → Bool} {v : V} {e : E}
    (inV : incident ends v e) (internal : ¬ crosses ends side e = true) :
    side (ends e).1 = side v := by
  have equal : side (ends e).1 = side (ends e).2 := by simpa [crosses] using internal
  rcases inV with h | h
  · rw [h]
  · rw [← h]
    exact equal

private theorem left_reads {ends : E → V × V} {side : V → Bool} {bits : E → ℕ} {v : V}
    (hv : side v = true) (e : {e // incident ends v e}) (z : BoundaryState ends side bits)
    (l : InteriorState ends side bits true) (r r' : InteriorState ends side bits false) :
    joinState z l r e.val = joinState z l r' e.val := by
  by_cases hc : crosses ends side e.val = true
  · simp [joinState,hc]
  · simp [joinState,hc,(side_at e.property hc).trans hv]

private theorem right_reads {ends : E → V × V} {side : V → Bool} {bits : E → ℕ} {v : V}
    (hv : ¬ side v = true) (e : {e // incident ends v e}) (z : BoundaryState ends side bits)
    (l l' : InteriorState ends side bits true) (r : InteriorState ends side bits false) :
    joinState z l r e.val = joinState z l' r e.val := by
  by_cases hc : crosses ends side e.val = true
  · simp [joinState,hc]
  · have h := (side_at e.property hc).trans (Bool.eq_false_iff.mpr hv)
    simp [joinState,hc,h]

private theorem boundary_card [Fintype E] [DecidableEq E] (ends : E → V × V) (side : V → Bool) (bits : E → ℕ) :
    Fintype.card (BoundaryState ends side bits) = 2 ^ ∑ e, if crosses ends side e then bits e else 0 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have sum := Fintype.sum_subtype_add_sum_subtype (fun e => crosses ends side e = true)
    (fun e => if crosses ends side e then bits e else 0)
  have a (e : Boundary ends side) : (if crosses ends side e.val then bits e.val else 0) = bits e.val :=
    ite_eq_left e.property
  have b (e : Inside ends side) : (if crosses ends side e.val then bits e.val else 0) = 0 := ite_eq_right e.property
  simpa only [a,b,Finset.sum_const_zero,add_zero] using sum

/-- The flattening for any cut factors through exactly the alphabet of the
crossing wires. The row and column indices may describe arbitrary local
physical configurations on their respective sides. -/
theorem cut_factorization {α β : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
    (ends : E → V × V) (bits : E → ℕ)
    (localTensor : LocalTensor ends bits X K) (side : V → Bool) (row : α → V → X) (col : β → V → X) :
    HasLinearFactorization
      (fun x y => contract ends bits localTensor fun v => if side v then row x v else col y v)
      (2 ^ ∑ e, if crosses ends side e then bits e else 0) := by
  classical
  let B := BoundaryState ends side bits
  let L := InteriorState ends side bits true
  let R := InteriorState ends side bits false
  let zeroL : L := fun _ => 0
  let zeroR : R := fun _ => 0
  let left (x : α) (z : B) (l : L) := ∏ v : {v // side v = true},
    localTensor v.val (row x v.val) (fun e => joinState z l zeroR e.val)
  let right (y : β) (z : B) (r : R) := ∏ v : {v // ¬ side v = true},
    localTensor v.val (col y v.val) (fun e => joinState z zeroL r e.val)
  let charge (x : α) (y : β) (state : EdgeState bits) :=
    ∏ v, localTensor v (if side v then row x v else col y v) (fun e => state e.val)
  have oneTerm (x : α) (y : β) (z : B) (l : L) (r : R) :
      charge x y (joinState z l r) = left x z l * right y z r := by
    unfold charge left right
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => side v = true)]
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      simp only [v.property,ite_true]
      exact congrArg (localTensor _ _) (funext fun e => left_reads v.property e z l r zeroR)
    · apply Finset.prod_congr rfl
      intro v _
      simp only [v.property]
      exact congrArg (localTensor _ _) (funext fun e => right_reads v.property e z l zeroL r)
  rw [← boundary_card]
  let number := Fintype.equivFin B
  refine ⟨fun x k => ∑ l : L, left x (number.symm k) l,
    fun k y => ∑ r : R, right y (number.symm k) r, ?_⟩
  ext x y
  change (∑ state : EdgeState bits, charge x y state) =
    ∑ k, (∑ l : L, left x (number.symm k) l) * ∑ r : R, right y (number.symm k) r
  calc
    _ = ∑ p : B × (L × R), charge x y (joinState p.1 p.2.1 p.2.2) :=
      Fintype.sum_equiv (splitState ends side bits) _ _ (fun state => by
        exact congrArg (charge x y) ((splitState ends side bits).left_inv state).symm)
    _ = ∑ z : B, (∑ l : L, left x z l) * ∑ r : R, right y z r := by
      simp only [Fintype.sum_prod_type,oneTerm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
    _ = _ := Fintype.sum_equiv number _ _ (fun z => by simp)

open WeightedCutCapacity

/-- Each of the six sites holds its own input bit from every copy. -/
def sixTensor {t : ℕ} (physical : Fin 6 → Fin t → Bool) : Bool :=
  decide (∀ i : Fin t, (4596679377998753786 : ℕ).testBit
    (PEqualNP.MetaComplexity.tableIndex (fun v => physical v i)) = true)

/-- Every finite tensor network on the six bit sites which computes all
coefficients of t independent copies has total wire width B satisfying
11,250,000^t ≤ 2^(6B). Parallel edges and loops are permitted. -/
theorem sixSite_wire_bound (K : Type*) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ends : ι → Fin 6 × Fin 6) (bits : ι → ℕ) (t : ℕ)
    (localTensor : LocalTensor ends bits (Fin t → Bool) K)
    (computes : ∀ physical, contract ends bits localTensor physical = if sixTensor physical then 1 else 0) :
    11250000 ^ t ≤ 2 ^ (6 * ∑ e, bits e) := by
  apply sixInput_total_bits K ends bits t
  intro s
  let side (v : Fin 6) := decide (v ∈ s.val)
  let row (x : Fin t → Fin 8) (v : Fin 6) (i : Fin t) := (x i).val.testBit ((s.val.filter (· < v)).card)
  let col (y : Fin t → Fin 8) (v : Fin 6) (i : Fin t) := (y i).val.testBit (((Finset.univ \ s.val).filter (· < v)).card)
  let physical (x y : Fin t → Fin 8) (v : Fin 6) := if side v then row x v else col y v
  have agrees (x y : Fin t → Fin 8) (i : Fin t) :
      (fun v => physical x y v i) = BalancedSixInputCuts.assignment s.val (x i) (y i) := by
    funext v
    by_cases h : v ∈ s.val <;> simp [physical,side,row,col,BalancedSixInputCuts.assignment,h]
  have entry (x y : Fin t → Fin 8) :
      sixTensor (physical x y) = tensorPowerTable (BalancedSixInputCuts.table s.val) t x y := by
    rw [Bool.eq_iff_iff]
    simp only [sixTensor,tensorPowerTable,BalancedSixInputCuts.table,decide_eq_true_eq,agrees]
    exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have matrix : (fun x y => contract ends bits localTensor (physical x y)) =
      incidenceMatrix K (tensorPowerTable (BalancedSixInputCuts.table s.val) t) := by
    funext x y
    rw [computes,entry]
    rfl
  have fact := cut_factorization ends bits localTensor side row col
  change HasLinearFactorization (fun x y => contract ends bits localTensor (physical x y)) _ at fact
  rw [matrix] at fact
  exact fact

/-- For a positive number of copies, the total wire width exceeds 3.9 bits per
copy. This rational lower bound uses only arithmetic on natural numbers. -/
theorem sixSite_per_copy (K : Type*) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ends : ι → Fin 6 × Fin 6) (bits : ι → ℕ) (t : ℕ) (positive : 0 < t)
    (localTensor : LocalTensor ends bits (Fin t → Bool) K)
    (computes : ∀ physical, contract ends bits localTensor physical = if sixTensor physical then 1 else 0) :
    39*t < 10 * ∑ e, bits e := by
  let B := ∑ e, bits e
  have h : 11250000 ^ t ≤ 2 ^ (6*B) := sixSite_wire_bound K ends bits t localTensor computes
  have powers : (2 : ℕ) ^ (117*t) < 2 ^ ((6*B)*5) := calc
    (2 : ℕ) ^ (117*t) = (2^117)^t := pow_mul _ _ _
    _ < (11250000^5)^t :=
      Nat.pow_lt_pow_left (by decide : (2 : ℕ)^117 < 11250000^5) (Nat.ne_of_gt positive)
    _ = (11250000 ^ t)^5 := by rw [← pow_mul, Nat.mul_comm 5 t, pow_mul]
    _ ≤ (2^(6*B))^5 := Nat.pow_le_pow_left h 5
    _ = 2^((6*B)*5) := (pow_mul _ _ _).symm
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powers
  change 39*t < 10*B
  omega

end PEqualNP.Methods.WireNetworkCuts
