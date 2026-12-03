import PEqualNP.Defs.MetaComplexity
import PEqualNP.Methods.MatrixTensorCertificate
import PEqualNP.Methods.BalancedSixInputCuts

/-! Tensor powers of the six-input desk table 15872053248632290544 under every
balanced bipartition. The lower-numbered bit on each side is its low bit. -/

namespace PEqualNP.Methods.Balanced127281

open PEqualNP.DiagonalRestriction

open PEqualNP.Methods.MatrixTensorCertificate

abbrev assignment := PEqualNP.Methods.BalancedSixInputCuts.assignment

/-- The original desk truth table with the two parties supplying the input. -/
def table (left : Finset (Fin 6)) (x y : Fin 8) : Bool :=
  (15872053248632290544 : ℕ).testBit (MetaComplexity.tableIndex (assignment left x y))

/-- The base of the tensor-power rank for a balanced split whose left side contains bit zero. -/
def rankBase (left : Finset (Fin 6)) : ℕ :=
  if left = {0, 1, 3} ∨ left = {0, 2, 4} then 7
  else if left = {0, 2, 5} ∨ left = {0, 3, 5} then 4
  else if left = {0, 1, 5} ∨ left = {0, 4, 5} then 5 else 6

/-- Exact rectangle-cover base on the balanced split. -/
def coverBase (left : Finset (Fin 6)) : ℕ :=
  if left = {0, 1, 3} ∨ left = {0, 2, 4} then 6
  else if left = {0, 1, 2} ∨ left = {0, 1, 4} ∨ left = {0, 2, 3} ∨ left = {0, 3, 4} then 5 else 4

private def sites : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
    {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}]

private theorem exhaustive : ∀ left : Finset (Fin 6), left.card = 3 → 0 ∈ left →
    ∃ s : Fin 10, sites s = left := by decide +kernel

private def rowMasks : Fin 10 → Fin 8 → ℕ := ![
  ![20, 4, 254, 174, 187, 11, 255, 175],
  ![54, 6, 254, 14, 170, 10, 255, 255],
  ![186, 10, 254, 206, 137, 9, 255, 207],
  ![154, 154, 254, 254, 139, 0, 255, 204],
  ![188, 12, 187, 11, 170, 170, 255, 175],
  ![184, 136, 255, 143, 171, 139, 238, 142],
  ![184, 184, 239, 239, 171, 136, 239, 136],
  ![252, 12, 238, 174, 171, 11, 238, 174],
  ![188, 188, 238, 238, 175, 0, 238, 170],
  ![236, 236, 235, 235, 239, 160, 234, 160]]

private def cells (s : Fin 10) (i j : Fin 8) : Bool :=
  (rowMasks s i).testBit j.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cellValues : ∀ s i j, cells s i j = table (sites s) i j := by decide +kernel

private def cert : (s : Fin 10) → Certificate 8 8 (rankBase (sites s)) (coverBase (sites s))
  | 0 =>
    ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6],
      ![![-1, 2, 0, -1, 1, 0],
      ![1, -2, 0, 1, -1, 1],
      ![0, 1, 0, 0, 0, 0],
      ![1, -1, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 1, -1],
      ![-1, 1, 1, -1, 0, 0]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![-1, 2, 1, -1, 1, 0],
      ![-1, 2, 0, 0, 1, 0]],
      ![0, 2, 3, 4, 5], ![2, 6, 1, 4, 0], ![207, 68, 240, 85, 220], ![4, 254, 11, 16, 170]⟩
  | 1 =>
    ⟨![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6],
      ![![0, 0, -1, 0, 0, 0, 1],
      ![0, 1, 0, -1, 0, 1, 0],
      ![0, 0, 0, 1, 0, -1, 0],
      ![0, -1, 0, 1, 0, 0, 0],
      ![1, -1, 0, 0, -1, 1, 0],
      ![0, 0, 0, 0, 1, -1, 0],
      ![-1, 1, 1, -1, 0, 0, 0]],
      ![![1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 1]],
      ![0, 1, 2, 3, 4, 6], ![4, 1, 6, 3, 5, 0], ![197, 207, 196, 212, 252, 192], ![54, 6, 254, 170, 10, 255]⟩
  | 2 =>
    ⟨![0, 1, 2, 3, 4, 6], ![0, 1, 2, 3, 4, 7],
      ![![0, 0, -1, 0, 0, 1],
      ![1, 0, -2, 1, -1, 1],
      ![-1, 0, 1, 0, 0, 0],
      ![-1, 1, 2, -1, 1, -1],
      ![0, 0, 1, -1, 0, 0],
      ![1, -1, -1, 1, 0, 0]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![-1, 1, 1, -1, 1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![0, 0, -1, 1, 0, 1]],
      ![0, 1, 2, 4, 5], ![4, 1, 2, 7, 0], ![69, 207, 204, 240, 208], ![186, 10, 206, 9, 137]⟩
  | 3 =>
    ⟨![0, 2, 4, 6, 7], ![0, 1, 2, 3, 4],
      ![![0, -1, 0, 1, 0],
      ![-1, 2, 1, -1, -1],
      ![-1, 1, 0, 0, 0],
      ![1, -1, 0, 0, 1],
      ![1, -1, -1, 1, 0]],
      ![![1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1]],
      ![0, 2, 4, 7], ![1, 5, 0, 2], ![79, 76, 80, 204], ![154, 254, 139, 204]⟩
  | 4 =>
    ⟨![0, 1, 2, 4, 6, 7], ![0, 1, 2, 3, 4, 5],
      ![![0, 0, 1, -1, -1, 1],
      ![-1, 0, -1, 1, 2, -1],
      ![0, 0, -1, 0, 1, 0],
      ![0, 1, 1, 0, -1, 0],
      ![0, 0, 0, 0, 1, -1],
      ![1, -1, 0, 0, -1, 1]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![-1, 1, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1]],
      ![0, 2, 3, 4, 6], ![2, 4, 0, 1, 6], ![195, 204, 64, 69, 244], ![12, 11, 255, 184, 170]⟩
  | 5 =>
    ⟨![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 5, 6],
      ![![-1, 1, 1, 0, 1, -1, -1],
      ![1, -2, -1, 0, -1, 2, 1],
      ![0, 0, 0, 1, 0, -1, 0],
      ![0, 1, 0, 0, 0, 0, 0],
      ![1, -1, 0, 0, -1, 1, 0],
      ![0, 0, 0, 0, 1, -1, 0],
      ![-1, 1, 1, -1, 0, 0, 0]],
      ![![1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 1],
      ![1, -1, -1, 1, -1, 1, 1]],
      ![0, 1, 2, 3, 4, 7], ![4, 3, 6, 0, 5, 1], ![5, 255, 60, 68, 204, 20], ![184, 136, 139, 238, 142, 171]⟩
  | 6 =>
    ⟨![0, 2, 4, 5], ![0, 2, 3, 4],
      ![![0, 0, 1, -1],
      ![0, 1, -1, 0],
      ![0, 0, 0, 1],
      ![1, 0, 0, -1]],
      ![![1, 0, 0, 0],
      ![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![0, 1, 0, 0],
      ![0, 0, 0, 1]],
      ![0, 2, 4, 5], ![4, 2, 0, 3], ![3, 76, 92, 255], ![184, 239, 171, 136]⟩
  | 7 =>
    ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6],
      ![![0, 1, 0, -1, 1, 0],
      ![0, -1, 0, 1, -1, 1],
      ![0, 1, 0, 0, 0, 0],
      ![1, -1, -1, 1, -1, 1],
      ![0, 0, 0, 0, 1, -1],
      ![0, 0, 1, -1, 0, 0]],
      ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0]],
      ![0, 1, 2, 3, 4], ![4, 2, 6, 1, 0], ![1, 207, 48, 68, 220], ![252, 12, 11, 238, 170]⟩
  | 8 =>
    ⟨![0, 2, 4, 7], ![0, 1, 2, 3],
      ![![0, -1, 1, 0],
      ![-1, 1, 0, 0],
      ![0, 1, 0, -1],
      ![1, -1, 0, 1]],
      ![![1, 0, 0, 0],
      ![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![0, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 0, 1]],
      ![0, 2, 4, 7], ![2, 6, 0, 1], ![3, 76, 16, 220], ![188, 238, 175, 170]⟩
  | 9 =>
    ⟨![0, 2, 4, 5, 6], ![0, 1, 2, 3, 5],
      ![![0, 1, 0, 0, -1],
      ![-1, -1, 1, 0, 1],
      ![0, -1, 1, 0, 0],
      ![1, 1, -1, -1, 0],
      ![0, 0, 0, 1, 0]],
      ![![1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0]],
      ![0, 2, 5, 6], ![2, 0, 5, 1], ![19, 28, 255, 92], ![236, 235, 160, 234]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ s, Valid (cells s) (cert s) := by decide +kernel

/-- For each balanced partition, oriented to put bit zero on the left, this gives
the exact incidence rank over every field and the minimum overlapping rectangle
cover for every number of independent copies. -/
theorem tensorPower_profile (K : Type*) [Field K] (left : Finset (Fin 6))
    (balanced : left.card = 3) (orientation : 0 ∈ left) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable (table left) t)).rank = rankBase left ^ t ∧
    HasRectangleCoverNumber (tensorPowerTable (table left) t) (coverBase left ^ t) := by
  obtain ⟨s, rfl⟩ := exhaustive left balanced orientation
  have he : cells s = table (sites s) := funext fun i => funext fun j => cellValues s i j
  rw [← he]
  let d := cert s
  have ok : Valid (cells s) d := checked s
  exact PEqualNP.Methods.MatrixTensorCertificate.tensorPower_profile K (cells s) d ok t

end PEqualNP.Methods.Balanced127281
