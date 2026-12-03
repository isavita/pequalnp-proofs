import GridChildPrices

namespace PEqualNP.Outside.V_meta_124687__k15

def certifiedOrListed (bank : List Voucher) (exceptions : List St)
    (area value k nu : ℕ) (s : St) : Bool :=
  bank.any (fun v => v.covers area value k nu s) || exceptions.contains s

private theorem from_coverage {bank : List Voucher} {exceptions : List St}
    {area value k nu limit : ℕ} {raw : List ℕ} {cuts : List (ℕ × ℕ)} {s : St}
    (verified : ∀ v ∈ bank, v.correct)
    (listed : ∀ child ∈ exceptions, ¬ feasibleBranch raw area value cuts limit k nu child)
    (accounted : certifiedOrListed bank exceptions area value k nu s = true) :
    ¬ feasibleBranch raw area value cuts limit k nu s := by
  simp only [certifiedOrListed, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at accounted
  rcases accounted with ⟨v,hv,uses⟩ | membership
  · simp only [Voucher.covers, Bool.and_eq_true, decide_eq_true_eq] at uses
    apply dismissRestriction uses.2
    exact fun run => verified v hv (build_mono_u run uses.1)
  · exact listed _ membership

/-- Every first gate either loses enough budget on a checked restriction or
is one of the explicitly listed states whose continuations were checked. -/
theorem children_with_exceptions {raw : List ℕ} {m t d lim : ℕ} {cuts : List (ℕ × ℕ)} {state : St}
    (bank : List Voucher) (verified : ∀ v ∈ bank, v.correct) (remainingB remainingU : List St)
    (provedB : ∀ child ∈ remainingB, ¬ feasibleBranch raw m t cuts lim (d+2) 1 child)
    (provedU : ∀ child ∈ remainingU, ¬ feasibleBranch raw m t cuts lim (d+2) 0 child)
    (notDone : state.ws.map W.tt ≠ [t])
    (binary : (kidsLB m (2^(mkPairs m t (List.range NM)).length-1)
      (packedGuard cuts.length) (d+2) state).all (certifiedOrListed bank remainingB m t (d+2) 1) = true)
    (unary : (kidsLU m (2^(mkPairs m t (List.range NM)).length-1)
      (packedGuard cuts.length) (d+2) state).all (certifiedOrListed bank remainingU m t (d+2) 0) = true) :
    ¬ feasibleBranch raw m t cuts lim (d+3) 1 state := by
  rintro ⟨prices,zs,length,unique,words,holds,trace⟩
  obtain ⟨isU,remaining,child,mem,budget,rest,short,unique',words',holds',trace'⟩ :=
    step_kidsL (valid_mkPairs m t (List.range NM)) prices unique words holds trace length notDone
  cases isU with
  | false =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false] at mem budget
    subst remaining
    exact from_coverage verified provedB (List.all_eq_true.mp binary child mem)
      ⟨prices, rest, short, unique', words', holds', trace'⟩
  | true =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false, ite_true] at mem budget
    have zero : remaining = 0 := by omega
    subst remaining
    exact from_coverage verified provedU (List.all_eq_true.mp unary child mem)
      ⟨prices, rest, short, unique', words', holds', trace'⟩

end PEqualNP.Outside.V_meta_124687__k15
#print axioms PEqualNP.Outside.V_meta_124687__k15.children_with_exceptions
