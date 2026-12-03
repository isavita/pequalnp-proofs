import EuclideanMeanWidthCircuit
import PEqualNP.Library.Helpers.CircuitSupportBounds

namespace PEqualNP.GeometricCircuitCertificate
open scoped Classical
open CircuitLowerBounds MonotoneTensorSlices SyntacticMultilinear
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- If any two labels at a site can be distinguished with the other sites held
fixed, the output must read at least q minus one distinct labels at every site.
This counts all gates in a circuit with fan-in at most two. -/
theorem size_of_distinguishable_labels {I : Type*} [Fintype I] {q w : Nat}
    (wire : Fin w → Sigma (fun _ : I => Fin q)) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (distinguishes : ∀ (i : I) (a b : Fin q), a ≠ b →
      ∃ x y : I → Fin q, x i = a ∧ y i = b ∧ (∀ j, j ≠ i → x j = y j) ∧
        C.eval (siteInput wire x) ≠ C.eval (siteInput wire y)) :
    Fintype.card I * (q - 1) ≤ C.size + 1 := by
  classical
  let S := support w C C.output
  let fiber (i : I) := S.filter (fun u => (wire u).1 = i)
  let seen (i : I) := (fiber i).image (fun u => (wire u).2)
  have perSite (i : I) : q - 1 ≤ (fiber i).card := by
    have missing : (seen i)ᶜ.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra different
      obtain ⟨x, y, hx, hy, others, separates⟩ := distinguishes i a b different
      apply separates
      apply wire_eq_of_agree_on_support
      intro u hu
      by_cases atSite : (wire u).1 = i
      · have label : (wire u).2 ∈ seen i :=
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, atSite⟩, rfl⟩
        have na : a ≠ (wire u).2 := fun h => Finset.mem_compl.mp ha (h ▸ label)
        have nb : b ≠ (wire u).2 := fun h => Finset.mem_compl.mp hb (h ▸ label)
        simp [atSite, hx, hy, na, nb]
      · simp only [others _ atSite]
    rw [Finset.card_compl, Fintype.card_fin] at missing
    exact (by omega : q - 1 ≤ (seen i).card) |>.trans Finset.card_image_le
  calc
    Fintype.card I * (q - 1) = ∑ _ : I, (q - 1) := by simp
    _ ≤ ∑ i : I, (fiber i).card := Finset.sum_le_sum (fun i _ => perSite i)
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (f := fun u => (wire u).1)
      (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    _ ≤ C.size + 1 := card_support_le_size_succ w C C.output fan

/-- With exact diagonal recognition, the normalized mean-width price and a
total-gate bound hold together for arbitrary binary gates. -/
theorem exact_diagonal_price_and_size {K G H : Type*} [Field K] [MetricSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I : Type} [Fintype I] [Nontrivial I]
    (P : SpectralPlacementPrices K G) (e : H → G) (he : Isometry e) (p : I ↪ H)
    (q : Nat) (positive : 0 < q) {w : Nat}
    (wire : Fin w → Sigma (fun _ : I => Fin q)) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (exactSupport : ∀ x : I → Fin q, C.eval (siteInput wire x) = true ↔
      ∃ a : Fin q, ∀ i, x i = a) :
    P.price (Raw.diagonal I K (Fin q)) (e ∘ p) =
      normalizedSpanWidth (Finset.univ.image (p : I → H)) (Finset.univ_nonempty.image p) *
        Real.logb 2 q ∧ Fintype.card I * (q - 1) ≤ C.size + 1 := by
  classical
  refine ⟨shared_alphabet_price_on_flat P e he p q positive, ?_⟩
  apply size_of_distinguishable_labels wire C fan
  intro i a b different
  obtain ⟨j, hji⟩ := exists_ne i
  let x := fun _ : I => a
  let y := Function.update x i b
  refine ⟨x, y, rfl, by simp [y], fun s hs => by simp [y, hs], ?_⟩
  intro equal
  have accepted := (exactSupport x).mpr ⟨a, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := (exactSupport y).mp (equal ▸ accepted)
  have hb : b = c := by simpa [y] using hc i
  have ha : a = c := by simpa [x, y, hji] using hc j
  exact different (ha.trans hb.symm)

#print axioms size_of_distinguishable_labels
#print axioms exact_diagonal_price_and_size
end PEqualNP.GeometricCircuitCertificate
