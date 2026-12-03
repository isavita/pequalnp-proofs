import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15

structure Voucher where
  basis : List ℕ
  region : ℕ
  cost : ℕ
  inversions : ℕ

def Voucher.correct (v : Voucher) := localRefute v.basis v.region v.cost v.inversions

def Voucher.covers (v : Voucher) (area value k nu : ℕ) (s : St) : Bool :=
  decide (nu ≤ v.inversions) && coversSupport v.basis area value k v.region v.cost s.ws

private lemma voucher_dismiss {v : Voucher} (cert : v.correct) {area value k nu : ℕ} {s : St}
    (uses : v.covers area value k nu s = true)
    (raw : List ℕ) (cuts : List (ℕ × ℕ)) (limit : ℕ) :
    ¬ feasibleBranch raw area value cuts limit k nu s := by
  simp only [Voucher.covers, Bool.and_eq_true, decide_eq_true_eq] at uses
  apply dismissRestriction uses.2
  exact fun build => cert (build_mono_u build uses.1)

theorem priced_children {raw : List ℕ} {m t d lim : ℕ} {cuts : List (ℕ × ℕ)} {state : St}
    (bank : List Voucher) (verified : ∀ v ∈ bank, v.correct)
    (notDone : state.ws.map W.tt ≠ [t])
    (binary : (kidsLB m (2 ^ (mkPairs m t (List.range NM)).length - 1)
      (packedGuard cuts.length) (d+2) state).all (fun s => bank.any (fun v => v.covers m t (d+2) 1 s)) = true)
    (unary : (kidsLU m (2 ^ (mkPairs m t (List.range NM)).length - 1)
      (packedGuard cuts.length) (d+2) state).all (fun s => bank.any (fun v => v.covers m t (d+2) 0 s)) = true) :
    ¬ feasibleBranch raw m t cuts lim (d+3) 1 state := by
  rintro ⟨prices,zs,length,unique,words,holds,trace⟩
  obtain ⟨isU,remaining,child,mem,budget,rest,short,unique',words',holds',trace'⟩ :=
    step_kidsL (valid_mkPairs m t (List.range NM)) prices unique words holds trace length notDone
  cases isU with
  | false =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false] at mem budget
    subst remaining
    obtain ⟨v,hv,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp binary child mem)
    exact voucher_dismiss (verified v hv) h raw cuts lim
      ⟨prices,rest,short,unique',words',holds',trace'⟩
  | true =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false, ite_true] at mem budget
    have zero : remaining = 0 := by omega
    subst remaining
    obtain ⟨v,hv,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp unary child mem)
    exact voucher_dismiss (verified v hv) h raw cuts lim
      ⟨prices,rest,short,unique',words',holds',trace'⟩

end PEqualNP.Outside.V_meta_124687__k15
