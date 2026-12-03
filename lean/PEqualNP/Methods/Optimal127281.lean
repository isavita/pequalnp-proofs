import PEqualNP.Methods.CutWeightDuality

namespace PEqualNP.Methods.Optimal127281

open PEqualNP.DiagonalRestriction PEqualNP.Methods.WeightedCutCapacity

abbrev Cut := Fin 31
abbrev Edge := Fin 15

private def masks : List ℕ := [1,2,4,8,16,32,3,5,9,17,33,6,10,18,34,12,20,36,24,40,48,7,11,19,35,13,21,37,25,41,49]
private def pairs : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- One representative of each nontrivial unordered bipartition of the six sites. -/
def left (s : Cut) : Finset (Fin 6) :=
  Finset.univ.filter (fun v => (masks.getD s.val 0).testBit v.val)

def endpoints (e : Edge) : Fin 6 × Fin 6 := pairs.getD e.val (0,0)

def crosses (s : Cut) (e : Edge) : Bool :=
  let p := endpoints e
  decide (p.1 ∈ left s) != decide (p.2 ∈ left s)

theorem all_cuts (s : Finset (Fin 6)) (nonempty : s.Nonempty) (proper : s ≠ Finset.univ) :
    ∃ i : Cut, left i = s ∨ left i = Finset.univ \ s := by
  have complete : ∀ v : Finset (Fin 6), v.Nonempty → v ≠ Finset.univ →
      ∃ i : Cut, left i = v ∨ left i = Finset.univ \ v := by decide +kernel
  exact complete s nonempty proper

theorem indices_exact :
    (∀ i j : Cut, left i = left j ∨ left i = Finset.univ \ left j → i = j) ∧
    (∀ u v : Fin 6, u ≠ v → ∃! e : Edge, endpoints e = (u,v) ∨ endpoints e = (v,u)) := by
  unfold ExistsUnique
  decide +kernel

private def table (m n : ℕ) (s : Finset (Fin 6)) (x : Fin m) (y : Fin n) : Bool :=
  SixSiteTensorWidth.deskFunction fun v => if v ∈ s then x.val.testBit ((s.filter (· < v)).card)
    else y.val.testBit (((Finset.univ \ s).filter (· < v)).card)

/-- Rank of the desk tensor with the row and column indices for the chosen bipartition. -/
noncomputable def cutRank (K : Type*) [Field K] (i : Cut) : ℕ :=
  if (left i).card = 3 then (incidenceMatrix K (table 8 8 (left i))).rank
  else if (left i).card = 2 then (incidenceMatrix K (table 4 16 (left i))).rank
  else (incidenceMatrix K (table 2 32 (left i))).rank

private def rankCap (i : Cut) : ℕ :=
  if (left i).card = 3 then Balanced127281.rankBase (left i)
  else if (left i).card = 2 then if left i = {0,5} then 3 else 4 else 2

private theorem special (K : Type*) [Field K] :
    (incidenceMatrix K (table 4 16 {0,5})).rank ≤ 3 := by
  classical
  let rows : Fin 3 → Fin 4 := ![0,2,3]
  let select : Fin 4 → Fin 3 := ![0,0,1,2]
  have same : ∀ (x : Fin 4) (y : Fin 16),
      table 4 16 {0,5} x y = table 4 16 {0,5} (rows (select x)) y := by decide +kernel
  let M := incidenceMatrix K (table 4 16 {0,5})
  let B := M.submatrix rows id
  have reconstruct : M = B.submatrix select id := by
    ext x y
    change (if table 4 16 {0,5} x y then (1:K) else 0) =
      (if table 4 16 {0,5} (rows (select x)) y then (1:K) else 0)
    rw [same x y]
  change M.rank ≤ 3
  calc
    _ = (B.submatrix select id).rank := congrArg Matrix.rank reconstruct
    _ ≤ B.rank := Matrix.rank_submatrix_le B select id
    _ ≤ 3 := by simpa using Matrix.rank_le_card_height B

private theorem balanced (K : Type*) [Field K] {i : Cut} (h : (left i).card = 3) :
    cutRank K i = rankCap i := by
  have zero : ∀ j : Cut, (left j).card = 3 → 0 ∈ left j := by decide +kernel
  have prof := (Balanced127281.tensorPower_profile K (left i) h (zero i h) 1).1
  have same : table 8 8 (left i) = Balanced127281.table (left i) := by
    funext x y
    rfl
  simpa only [cutRank,rankCap,h,ite_true,tensorPowerTable_rank,pow_one,same] using prof

private theorem cap (K : Type*) [Field K] (i : Cut) : cutRank K i ≤ rankCap i := by
  classical
  by_cases three : (left i).card = 3
  · exact (balanced K three).le
  by_cases two : (left i).card = 2
  · rw [cutRank,rankCap,ite_eq_right three,ite_eq_right three,ite_eq_left two,ite_eq_left two]
    by_cases h : left i = {0,5}
    · rw [ite_eq_left h,h]
      exact special K
    · rw [ite_eq_right h]
      simpa using Matrix.rank_le_card_height (incidenceMatrix K (table 4 16 (left i)))
  · rw [cutRank,rankCap,ite_eq_right three,ite_eq_right three,ite_eq_right two,ite_eq_right two]
    simpa using Matrix.rank_le_card_height (incidenceMatrix K (table 2 32 (left i)))

private abbrev Form := Fin 4 → ℤ

private def costForm (e : Edge) : Form := 
  (![![242,-50,-25,-25],
    ![68,-50,50,-25],
    ![68,-50,50,-25],
    ![242,-50,-25,-25],
    ![-308,200,-50,100],
    ![104,-50,-25,50],
    ![254,100,-25,-100],
    ![-22,-50,50,50],
    ![-122,50,25,25],
    ![230,-50,-100,50],
    ![254,100,-25,-100],
    ![-296,50,100,25],
    ![104,-50,-25,50],
    ![-296,50,100,25],
    ![-122,50,25,25]] : Edge → Form) e

private def scoreForm (r : ℕ) : Form :=
  if r=2 then ![1,0,0,0] else if r=3 then ![0,1,0,0] else if r=4 then ![2,0,0,0]
  else if r=5 then ![0,0,1,0] else if r=6 then ![1,1,0,0] else ![0,0,0,1]

private noncomputable def coordinates : Fin 4 → ℝ :=
  ![1000,1000 * Real.logb 2 3,1000 * Real.logb 2 5,1000 * Real.logb 2 7]

private noncomputable def evaluate (v : Form) : ℝ := ∑ j, (v j : ℝ) * coordinates j

private def lower : Form := ![1000,1584,2321,2807]
private def upper : Form := ![1000,1585,2322,2808]

set_option maxRecDepth 8192 in
private theorem logBounds {n lo hi : ℕ} (pos : 0<n) (low : 2^lo ≤ n^1000) (up : n^1000 ≤ 2^hi) :
    (lo : ℝ) ≤ 1000*Real.logb 2 n ∧ 1000*Real.logb 2 n ≤ hi := by
  have rpos : 0 < (n:ℝ) := by exact_mod_cast pos
  have a : (2:ℝ)^lo ≤ (n:ℝ)^1000 := by exact_mod_cast low
  have b : (n:ℝ)^1000 ≤ (2:ℝ)^hi := by exact_mod_cast up
  have lh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos (by norm_num : (0:ℝ)<2) lo) a
  have rh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos rpos 1000) b
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_ofNat] using And.intro lh rh

set_option maxRecDepth 8192 in
private theorem coordinateBounds (i : Fin 4) :
    (lower i : ℝ) ≤ coordinates i ∧ coordinates i ≤ (upper i : ℝ) := by
  fin_cases i
  · norm_num [coordinates,lower,upper]
  · exact logBounds (n := 3) (lo := 1584) (hi := 1585) (by decide) (by decide +kernel) (by decide +kernel)
  · exact logBounds (n := 5) (lo := 2321) (hi := 2322) (by decide) (by decide +kernel) (by decide +kernel)
  · exact logBounds (n := 7) (lo := 2807) (hi := 2808) (by decide) (by decide +kernel) (by decide +kernel)

private def intervalLower (v : Form) : ℤ :=
  ∑ j, v j * (if 0 ≤ v j then lower j else upper j)

private theorem intervalSound (v : Form) : (intervalLower v : ℝ) ≤ evaluate v := by
  rw [intervalLower,evaluate,Int.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Int.cast_mul]
  by_cases pos : 0 ≤ v j
  · rw [ite_eq_left pos]
    exact mul_le_mul_of_nonneg_left (coordinateBounds j).1 (by exact_mod_cast pos)
  · rw [ite_eq_right pos]
    exact mul_le_mul_of_nonpos_left (coordinateBounds j).2 (by exact_mod_cast le_of_not_ge pos)

private theorem logFour : Real.logb 2 4 = 2 := by
  rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  norm_num

private theorem logSix : Real.logb 2 6 = 1+Real.logb 2 3 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]

private theorem scoreEval (i : Cut) : evaluate (scoreForm (rankCap i)) = 1000*Real.logb 2 (rankCap i) := by
  have options : ∀ s : Cut, rankCap s = 2 ∨ rankCap s = 3 ∨ rankCap s = 4 ∨
      rankCap s = 5 ∨ rankCap s = 6 ∨ rankCap s = 7 := by decide +kernel
  rcases options i with h|h|h|h|h|h <;> rw [h] <;>
    norm_num [evaluate,scoreForm,coordinates,Fin.sum_univ_succ,logFour,logSix,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] <;> ring

private def capacityForm (s : Cut) (j : Fin 4) : ℤ :=
  ∑ e : Edge, if crosses s e then costForm e j else 0

private def selectedForm (s : Cut) (j : Fin 4) : ℤ :=
  if (left s).card = 3 then scoreForm (rankCap s) j else 0

private lemma evaluateSum {α : Type*} [Fintype α] (v : α → Form) :
    evaluate (fun j => ∑ a, v a j) = ∑ a, evaluate (v a) := by
  simp only [evaluate,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma evaluateMargin (a b : Form) :
    evaluate (fun j => a j - 300*b j) = evaluate a - 300*evaluate b := by
  simp only [evaluate,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

private lemma evaluateZero : evaluate (fun _ => 0) = 0 := by simp [evaluate]

private noncomputable def price (e : Edge) : ℝ := evaluate (costForm e)/300000

private lemma pricesNonnegative (e : Edge) : 0 ≤ price e := by
  have ok : ∀ x : Edge, 0 ≤ intervalLower (costForm x) := by decide +kernel
  have h : (0:ℝ) ≤ (intervalLower (costForm e) : ℝ) := by exact_mod_cast ok e
  exact div_nonneg (h.trans (intervalSound _)) (by norm_num)

private lemma covers (K : Type*) [Field K] (s : Cut) :
    Real.logb 2 (cutRank K s) ≤ ∑ e, if crosses s e then price e else 0 := by
  have ok : ∀ i : Cut, 0 ≤ intervalLower (fun j => capacityForm i j - 300*scoreForm (rankCap i) j) :=
    by decide +kernel
  have h : (0:ℝ) ≤ (intervalLower (fun j => capacityForm s j - 300*scoreForm (rankCap s) j) : ℝ) := by
    exact_mod_cast ok s
  have bound := h.trans (intervalSound _)
  rw [evaluateMargin,scoreEval] at bound
  have sum : evaluate (capacityForm s) / 300000 = ∑ e, if crosses s e then price e else 0 := by
    change evaluate (fun j => ∑ e : Edge, if crosses s e then costForm e j else 0) / 300000 = _
    rw [evaluateSum (fun e j => if crosses s e then costForm e j else 0),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    cases crosses s e <;> simp [price,evaluateZero]
  rw [← sum]
  have le : Real.logb 2 (cutRank K s) ≤ Real.logb 2 (rankCap s) := by
    by_cases z : cutRank K s = 0
    · rw [z,Nat.cast_zero,Real.logb_zero]
      apply Real.logb_nonneg (by norm_num)
      have hc : ∀ i : Cut, 1 ≤ rankCap i := by decide +kernel
      exact_mod_cast hc s
    · apply Real.logb_le_logb_of_le (by norm_num)
      · exact_mod_cast Nat.pos_of_ne_zero z
      · exact_mod_cast cap K s
  exact le.trans (by linarith)

private theorem optimumLog : Real.logb 2 25401600 =
    8+4*Real.logb 2 3+2*Real.logb 2 5+2*Real.logb 2 7 := by
  rw [show (25401600:ℝ)=2^8*3^4*5^2*7^2 by norm_num]
  rw [Real.logb_mul (x := (2:ℝ)^8*3^4*5^2) (y := 7^2) (by norm_num) (by norm_num),
    Real.logb_mul (x := (2:ℝ)^8*3^4) (y := 5^2) (by norm_num) (by norm_num),
    Real.logb_mul (x := (2:ℝ)^8) (y := 3^4) (by norm_num) (by norm_num)]
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),Nat.cast_ofNat,mul_one]

private theorem totalPrice : ∑ e, price e = Real.logb 2 25401600/6 := by
  have totals : (fun j => ∑ e : Edge, costForm e j) = (![400,200,100,100] : Form) := by decide +kernel
  simp only [price,← Finset.sum_div,← evaluateSum,totals,optimumLog]
  norm_num [evaluate,coordinates,Fin.sum_univ_succ]
  ring

/-- Uniform weight on the ten balanced cuts, and zero weight on every other cut. -/
noncomputable def balancedWeight (s : Cut) : ℝ := if (left s).card = 3 then 1/6 else 0

private theorem admissible (e : Edge) : edgeWeight crosses balancedWeight e ≤ 1 := by
  have count : ∀ a : Edge, (∑ i : Cut, if crosses i a && decide ((left i).card = 3) then 1 else 0) = (6:ℕ) :=
    by decide +kernel
  calc
    edgeWeight crosses balancedWeight e =
        (∑ i : Cut, ((if crosses i e && decide ((left i).card = 3) then 1 else 0 : ℕ) : ℝ)) / 6 := by
      rw [edgeWeight,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (left i).card = 3 <;> cases crosses i e <;> simp [h,balancedWeight]
    _ ≤ 1 := by rw [← Nat.cast_sum,count]; norm_num

private theorem attained (K : Type*) [Field K] :
    ∑ i, balancedWeight i * Real.logb 2 (cutRank K i) = Real.logb 2 25401600 / 6 := by
  have totals : (fun j => ∑ i : Cut, selectedForm i j) = (![8,4,2,2] : Form) := by decide +kernel
  calc
    _ = ∑ i : Cut, evaluate (selectedForm i) / 6000 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (left i).card = 3
      · have eq : selectedForm i = scoreForm (rankCap i) := by funext j; simp [selectedForm,h]
        rw [balancedWeight,ite_eq_left h,balanced K h,eq,scoreEval]
        ring
      · have eq : selectedForm i = fun _ => 0 := by funext j; simp [selectedForm,h]
        simp [balancedWeight,h,eq,evaluateZero]
    _ = _ := by
      rw [← Finset.sum_div,← evaluateSum,totals,optimumLog]
      norm_num [evaluate,coordinates,Fin.sum_univ_succ]
      ring

/-- Across all 31 bipartitions and all nonnegative real cut weights charging
each site pair at most once, the largest weighted log rank is attained on the
ten balanced partitions. This certifies the optimum over every field. -/
theorem optimal_cut_weight (K : Type*) [Field K] :
    IsGreatest {value : ℝ | ∃ w : Cut → ℝ, (∀ s, 0 ≤ w s) ∧
      (∀ e : Edge, edgeWeight crosses w e ≤ 1) ∧
      value = ∑ s, w s * Real.logb 2 (cutRank K s)} (Real.logb 2 25401600/6) := by
  constructor
  · refine ⟨balancedWeight,?_,admissible,(attained K).symm⟩
    intro s
    unfold balancedWeight
    split <;> norm_num
  · rintro value ⟨w,nonneg,feasible,rfl⟩
    rw [← totalPrice]
    exact CutWeightDuality.cut_weight_duality crosses (fun i => Real.logb 2 (cutRank K i)) w price
      nonneg pricesNonnegative feasible (covers K)

end PEqualNP.Methods.Optimal127281
