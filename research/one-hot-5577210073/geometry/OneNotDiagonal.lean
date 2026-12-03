import EuclideanMeanWidthCircuit
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.GeometricCircuitCertificate
open scoped Classical
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneTensorSlices
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.FleetCertificates

private def rejectBoth : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [2]⟩], 3⟩

/-- At any two distinct sites, two equality tests can detect one inconsistent
pair of symbols. A single negation accepts the entire diagonal support and
rejects that pair, at every alphabet size. The spectral price remains exact. -/
theorem oneNot_diagonal_separator {K G H : Type*} [Field K] [MetricSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I : Type} [Fintype I] [Nontrivial I]
    (P : SpectralPlacementPrices K G) (e : H → G) (he : Isometry e) (p : I ↪ H)
    (q : Nat) (hq : 2 ≤ q) :
    P.price (Raw.diagonal I K (Fin q)) (e ∘ p) =
      normalizedSpanWidth (Finset.univ.image (p : I → H)) (Finset.univ_nonempty.image p) *
        Real.logb 2 q ∧
    ∃ (wire : Fin 2 → Sigma (fun _ : I => Fin q)) (anchor : I → Fin q) (C : Circuit),
      FanInTwo C ∧ NestedCover.ReadsBack 2 C ∧ C.size = 2 ∧
      NotBracket.notCount C = 1 ∧ gateCount true C = 0 ∧
      (∀ x : I → Fin q, (Raw.diagonal I K (Fin q)).coeff x ≠ 0 →
        C.eval (siteInput wire x) = true) ∧ C.eval (siteInput wire anchor) = false := by
  classical
  refine ⟨shared_alphabet_price_on_flat P e he p q (by omega), ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this
  let wire : Fin 2 → Sigma (fun _ : I => Fin q) := ![⟨i, a⟩, ⟨j, b⟩]
  let anchor (s : I) := if s = i then a else b
  have eval (x : I → Fin q) :
      rejectBoth.eval (siteInput wire x) = !(decide (x i = a) && decide (x j = b)) := by
    by_cases hx : x i = a <;> by_cases hy : x j = b <;>
      simp [rejectBoth, Circuit.eval, Circuit.wires, siteInput, List.ofFn_succ,
        wire, GateOp.eval, List.getD, hx, hy]
  refine ⟨wire, anchor, rejectBoth, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [FanInTwo, rejectBoth]
  · intro g hg
    change g < 2 at hg
    interval_cases g <;> simp [NestedCover.gateAt, rejectBoth]
  · intro x support
    rw [eval]
    by_cases ha : x i = a
    · have hb : x j ≠ b := by
        intro hb
        obtain ⟨c, hc⟩ := matching_support (K := K) (fun _ : I => Equiv.refl (Fin q))
          x (by simpa [matchingTensor] using support)
        have hac : x i = c := hc i
        have hbc : x j = c := hc j
        exact hab (ha.symm.trans (hac.trans (hbc.symm.trans hb)))
      simp [ha, hb]
    · simp [ha]
  · rw [eval]
    simp [anchor, Ne.symm hij]

#print axioms oneNot_diagonal_separator
end PEqualNP.GeometricCircuitCertificate
