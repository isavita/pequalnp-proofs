import PlaneFivePrice
import IntegralRankSpecialization
import Mathlib.Algebra.Field.ZMod

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def pivotRow : Fin 15 → Fin 31 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def pivotCol : Fin 15 → Fin 31 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

-- Each row stores three binary digits per residue, least significant entry first.
private def leftData : Array Nat := #[5026336506441, 5026319962696, 5026187612737, 5025128813065, 5016658415689, 4948895236680, 4406789804609, 69946348041, 559570784329, 4476566274633, 628158108233, 5025264865864, 5017746838081, 4957602615817, 4476448837705, 627218612809, 5017748902473, 4957619130953, 4476580958793, 628275581513, 5026204652105, 5025265128009, 5017748935241, 4957619393097, 4476583055944, 628292358720, 5026338869761, 5026338869256, 5026338865217, 5026338832905, 5026338574409]
private def rightData : Array Nat := #[1470226278359324485312577537, 484780657136714137825443848, 3878245257093713102603550784, 4061997471152702683208483328, 5628915192385311653373153280, 697550900055879723002134528, 5580407200447037784017076224, 212772904836605324642222080, 1702183238692842597137776640, 3114358419280827052197937152, 3134754321129393657951027200, 2524397906023878617972342784, 3734532716037489338661994496, 3009031874491383975000408064, 1421718324080295835563196416]
private def inverseData : Array Nat := #[10619746030369, 15638553838665, 10678639801363, 20001822224964, 11099609338369, 15541646430243, 9908834603747, 6359035451147, 19930332889857, 6634821464771, 6830224938516, 5644684144796, 18150591661276, 18279986898625, 5189853890826]

private def digit (x : Array Nat) (i j : Nat) : Nat :=
  (x[i]! >>> (3*j)) &&& 7

private def dot (f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dot f g n + f n * g n

private theorem cast_dot (n : Nat) (f g : Nat → Nat) :
    ((dot f g n : Nat) : ZMod 5) = ∑ t : Fin n, (f t.val : ZMod 5) * (g t.val : ZMod 5) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_castSucc]
    rfl

private def block {a b : Nat} (x : Array Nat) : Matrix (Fin a) (Fin b) (ZMod 5) :=
  Matrix.of fun i j => (digit x i.val j.val : ZMod 5)

private def L := @block 31 15 leftData
private def R := @block 15 31 rightData
private def V := @block 15 15 inverseData
private def plane := indicator (ZMod 5) nonincidence
private def bit (i j : Fin 31) : Nat := if nonincidence i j then 1 else 0

private theorem cast_bit (i j : Fin 31) : ((bit i j : Nat) : ZMod 5) = plane i j := by
  cases h : nonincidence i j <;> simp [bit,plane,indicator,h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorization : L * R = plane := by
  have check : ∀ i j : Fin 31, dot (digit leftData i.val) (fun t => digit rightData t j.val) 15 % 5
      = bit i j % 5 := by decide +kernel
  ext i j
  rw [Matrix.mul_apply, ← cast_bit]
  change (∑ t : Fin 15, (digit leftData i.val t.val : ZMod 5) * (digit rightData t.val j.val : ZMod 5)) = _
  rw [← cast_dot 15 (digit leftData i.val) (fun t => digit rightData t j.val)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (check i j)

private def selected (i : Fin 15) (t : Nat) : Nat := bit (pivotRow i) (pivotCol (Fin.ofNat 15 t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem right_inverse : plane.submatrix pivotRow pivotCol * V = 1 := by
  have check : ∀ i j : Fin 15, dot (selected i) (fun t => digit inverseData t j.val) 15 % 5 =
      (if i=j then 1 else 0) % 5 := by decide +kernel
  ext i j
  have coord (t : Fin 15) : plane (pivotRow i) (pivotCol t) = (selected i t.val : ZMod 5) := by
    simpa [selected] using (cast_bit (pivotRow i) (pivotCol t)).symm
  simp only [Matrix.mul_apply, Matrix.submatrix_apply,coord, V, block,Matrix.of_apply]
  rw [← cast_dot 15 (selected i) (fun t => digit inverseData t j.val)]
  have val := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (check i j)
  simpa [Matrix.one_apply] using val

/-- The desk's Boolean nonincidence indicator has rank fifteen in characteristic five. -/
theorem nonincidence_rank_char_five (K : Type*) [Field K] [CharP K 5] :
    (indicator K nonincidence).rank = 15 := by
  have upper := (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width : L.rank ≤ 15)
  rw [factorization] at upper
  have lower := Matrix.rank_mul_le_left (plane.submatrix pivotRow pivotCol) V
  rw [right_inverse,Matrix.rank_one,Fintype.card_fin] at lower
  have eq : plane.rank = 15 := upper.antisymm (lower.trans (Matrix.rank_submatrix_le plane pivotRow pivotCol))
  let φ : ZMod 5 →+* K := ZMod.castHom (dvd_refl 5) K
  have mapped : plane.map φ = indicator K nonincidence := by
    ext i j
    cases s : nonincidence i j <;> simp [plane,indicator,Matrix.map_apply,s]
  rw [← mapped,field_extension_rank,eq]

/-- The characteristic-five rank fixes the two-site tensor price at every placement. -/
theorem nonincidence_price_char_five {K X : Type*} [Field K] [CharP K 5] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (indicator K nonincidence)) p = dist (p 0) (p 1) * Real.logb 2 15 := by
  have h := nonincidence_rank_char_five K
  rw [table_price_rank _ (by omega),h]
  norm_num

#print axioms nonincidence_rank_char_five
#print axioms nonincidence_price_char_five
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleDesign.PlaneFive
