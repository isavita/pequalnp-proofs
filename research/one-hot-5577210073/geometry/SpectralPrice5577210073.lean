import DiagonalRestrictionPrices

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section
open scoped Classical

def signedCell (negative : Bool) (r c : Fin 6) : Bool :=
  if negative then !(Nat.testBit 5577210073 (6*r.val+c.val))
  else Nat.testBit 5577210073 (6*r.val+c.val)

private def pick (negative : Bool) : Fin 6 → Fin 6 :=
  if negative then ![1,2,3,5,0,4] else ![0,5,1,4,3,2]

private def column (negative : Bool) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (pick negative) (by
    have all : ∀ b, (∀ i j, pick b i = pick b j → i = j) ∧
        (∀ j, ∃ i, pick b i = j) := by decide +kernel
    exact all negative)

private def bases (negative : Bool) (i : Fin 2) : Equiv.Perm (Fin 6) :=
  if i = 0 then Equiv.refl _ else column negative

/-- Both signs of the desk table support a six-symbol shared tensor.
Its exact spectral price at two sites is their distance times log base two of six. -/
theorem signed_six_price {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) (negative : Bool) :
    ∃ T : Raw.{0} (Fin 2) K, ∃ dims : ∀ i, T.Leg i ≃ Fin 6,
      (∀ x, T.coeff x ≠ 0 → signedCell negative (dims 0 (x 0)) (dims 1 (x 1)) = true) ∧
      P.price T p = dist (p 0) (p 1) * Real.logb 2 6 := by
  refine ⟨matchingTensor K (bases negative),fun _ => Equiv.refl _,?_,?_⟩
  · intro x nz
    obtain ⟨j,same⟩ := matching_support (bases negative) x nz
    have yes : ∀ b k, signedCell b k (pick b k) = true := by decide +kernel
    change signedCell negative (x 0) (x 1) = true
    rw [same 0,same 1]
    simpa [bases,column,Equiv.ofBijective] using yes negative j
  · have price := diagonal_price_exact P p (matchingTensor K (bases negative)) (q := 6)
      (by decide) (matching_equivalent (K := K) (bases negative))
    have sites : Finset.univ.image (p : Fin 2 → X) = {p 0,p 1} := by simp [Finset.univ_fin2]
    rw [sites,P.diagonal_pair] at price
    exact price

/-- The shared symbols of independently signed copies combine into a single
alphabet. Its price is additive in the number of factors, in every characteristic. -/
theorem signed_product_price {K X : Type*} [Field K] [PseudoMetricSpace X]
    {F : Type} [Fintype F] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) (negative : F → Bool) :
    ∃ T : Raw.{0} (Fin 2) K, ∃ dims : ∀ i, T.Leg i ≃ (F → Fin 6),
      (∀ x, T.coeff x ≠ 0 → ∀ f, signedCell (negative f) (dims 0 (x 0) f) (dims 1 (x 1) f) = true) ∧
      P.price T p = dist (p 0) (p 1) * (Fintype.card F * Real.logb 2 6) := by
  classical
  let q := Fintype.card (F → Fin 6)
  let code : (F → Fin 6) ≃ Fin q := Fintype.equivFin _
  let perm : Equiv.Perm (F → Fin 6) := Equiv.piCongrRight (fun f => column (negative f))
  let relabel : Fin 2 → Equiv.Perm (Fin q) := fun i =>
    if i = 0 then Equiv.refl _ else (code.symm.trans perm).trans code
  have positive : 0 < q := Fintype.card_pos
  refine ⟨matchingTensor K relabel,fun _ => code.symm,?_,?_⟩
  · intro x nz f
    obtain ⟨j,same⟩ := matching_support relabel x nz
    have yes : ∀ b k, signedCell b k (pick b k) = true := by decide +kernel
    change signedCell (negative f) (code.symm (x 0) f) (code.symm (x 1) f) = true
    rw [same 0,same 1]
    simpa [relabel,perm,column,Equiv.ofBijective] using yes (negative f) (code.symm j f)
  · have price := diagonal_price_exact P p (matchingTensor K relabel) positive
      (matching_equivalent (K := K) relabel)
    have sites : Finset.univ.image (p : Fin 2 → X) = {p 0,p 1} := by simp [Finset.univ_fin2]
    rw [sites,P.diagonal_pair] at price
    simpa [q,Fintype.card_fun,Real.logb_pow] using price

#print axioms signed_product_price
#print axioms signed_six_price
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
