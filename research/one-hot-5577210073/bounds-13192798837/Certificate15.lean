import Root15Case3965
import Root15Case3582
import Root15Case3579
import Root15Case3935
import Root15Case3567
import Root15Case3966
import Root15Case2045
import Root15Case4030
import Root15Case3575
import Root15Case3837
import Root15Case4027
import Root15Case3039
import Root15Case4015
import Root15Case2015
import Root15Case3823
import Root15Case2039
import Root15Case3581
import Root15Case3069
import Root15Case3551
import Root15Case3835
import Root15Case3959
import Root15Case3067
import Root15Case3951
import Root15Case4029
import Root15Case4023
import Root15Case3070
import Root15Case3807
import Root15Case3963
import Root15Case3838
import Root15Case2046
import Root15Case2043
import Root15Case3055
import Root15Case3831
import Root15Case3967Split
import Root15Case3063Split
import Root15Case3999Split
import Root15Case2031Split
import Root15Case4093Split
import Root15Case3583Split
import Root15Case4094Split
import Root15Case4091Split
import Root15Case3839Split
import Root15Case4063Split
import Root15Case2047Split
import Root15Case4031Split
import Root15Case4087Split
import Root15Case3071Split
import Root15Case4079Split
import Root15Case4095Split
namespace PEqualNP.Outside.V_meta_125004_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev I5 : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Eo:List E:=T 68719476735 13192798837 [] F
abbrev Eh:List (List E):=Eo.sublists.filter (fun l=>c7 68719476735 [] l&&V 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dk:Eh.all (fun l=>I5.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Ce {m:ℕ} (h:N 68719476735 (B m) 14 (B m)) (zs:List ℕ)
  (hk:zs.length<=14) :
  ¬g4 (a9 68719476735) (d1 68719476735) 13192798837 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Cv x (H0 F m x hx)
  simpa [Bool.and_eq_true,e7,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dr
  (every:∀ m ∈ I5,N 68719476735 (B m) 14 (B m)):y6 68719476735 14:=by
 apply a2
 apply r5
 have chk:Z 68719476735 13192798837 55526677898 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 []=true:=by decide +kernel
 apply Cz (B6 (A:=F) chk) a1
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Dk l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Ce (every m hm) zs hz hp
theorem excluded_gate_budget : y6 d3 14 := Dr (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2015 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2031 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2039 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2043 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2045 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2046 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_2047 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3039 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3055 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3063 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3067 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3069 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3070 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3071 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3551 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3567 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3575 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3579 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3581 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3582 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3583 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3807 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3823 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3831 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3835 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3837 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3838 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3839 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3935 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3951 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3959 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3963 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3965 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3966 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3967 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_3999 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4015 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4023 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4027 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4029 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4030 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4031 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4063 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4079 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4087 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4091 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4093 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4094 (G (P := fun a : ℕ => N 68719476735 (B a) 14 (B a)) root_14_4095 a1)))))))))))))))))))))))))))))))))))))))))))))))))

theorem minimum_lower (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hn : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 13192798837 (6 * i.val + j.val)) C) : 15 ≤ C.size := by
  by_contra small
  exact refute_core excluded_gate_budget C (fun gate mem => ⟨(hf gate mem).1, (hf gate mem).2⟩)
    hn (by omega) hr
#print axioms minimum_lower
end PEqualNP.Outside.V_meta_125004_aux
