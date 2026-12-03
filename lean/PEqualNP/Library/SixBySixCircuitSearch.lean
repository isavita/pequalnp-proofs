import PEqualNP.Outside.V_meta_124111__k15

/- The evaluator and completeness proofs are adapted from the project's
   V_meta_124111__k15, under Apache License 2.0. This file shares its
   table-independent declarations and makes the target truth table an argument. -/

namespace PEqualNP.SixBySixCircuitSearch

open PEqualNP.Outside.V_meta_124111__k15_aux hiding T T8 chk K4 j0 b7 zb7 M2 T6 o1 Ctx K0 X4 M8 D9 G8 z7 N0 f5 M0 W6 D0 O8 n5 y4 A6 A7 Imp imp_inherit imp_sym I8 imp_of_chk_sym imp_of_chk za3 za7 no_rep

/- The search is parameterized by the Boolean table in row-major bit order. -/
section Table
variable {T : ℕ}

section CoreTheory
variable {R:ℕ->ℕ}
lemma T8 {mz tm fm y:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hy:y&&&mz=y) (hd:Dom tm fm y tm):y=tm:=by
 apply Nat.eq_of_testBit_eq;intro i
 have hymz:y.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [← hy,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
 have htm_mz:tm.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [htm,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
 cases ht:tm.testBit i with
 | true=>exact hd.1 i ht ht
 | false =>
  cases hmz:mz.testBit i with
  | false =>
   cases hyi:y.testBit i with
   | false=>rfl
   | true=>exact absurd (hymz hyi) (by simp [hmz])
  | true =>
   have hf:fm.testBit i=true:=by rw [hfm,Nat.testBit_xor,hmz,ht];rfl
   exact hd.2 i hf ht
lemma sol_dom_replace {mz tm fm q:ℕ} {V:Set ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (h:Sol Z0 mz tm q V):∀ {W:Set ℕ},(∀ x∈V,∃ y∈W,Dom tm fm y x)->(∀ y∈W,y&&&mz=y)->Sol Z0 mz tm q W:=by
 induction h with
 | done ht =>
  intro W hdom hsub
  obtain ⟨y,hyW,hyd⟩:=hdom tm ht
  rw [T8 htm hfm (hsub y hyW) hyd] at hyW
  exact .done hyW
 | @bi q V d a b ha hb _ _ ih =>
  intro W hdom hsub
  obtain ⟨a',ha'W,ha'd⟩:=hdom a ha
  obtain ⟨b',hb'W,hb'd⟩:=hdom b hb
  refine .bi (d:=d) ha'W hb'W (E5 _ _ _) (ih ?_ ?_)
  · intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hxV
    · exact ⟨op d a' b',Set.mem_insert _ _,Dom.op d ha'd hb'd⟩
    · obtain ⟨y,hyW,hyd⟩:=hdom x hxV
      exact ⟨y,Set.mem_insert_of_mem _ hyW,hyd⟩
  · intro y hy
    rcases Set.mem_insert_iff.1 hy with rfl | hyW
    · rw [r7,hsub a' ha'W,hsub b' hb'W]
    · exact hsub y hyW
lemma bi_no_dom {mz tm fm a b k:ℕ} {d:Bool} {S S':Finset ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hSsub:∀ x∈S,x&&&mz=x) (h:Bi R d a b S S') (hl:Live R mz tm k S') (hm:∀ q < k + 1,¬ Sol Z0 mz tm q (C mz S)) {u:ℕ} (hu:u∈C mz S) (hdom:Dom tm fm u (op d a b)):False:=by
 refine hm k (by omega) (sol_dom_replace htm hfm hl.sol (W:=C mz S) ?_ ?_)
 · intro x hx
   have hsub:=h.sub.2.2 hx
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hxS
   · exact ⟨u,hu,hdom⟩
   · exact ⟨x,k8 _ _ (by simpa using hxS),Dom.refl tm fm x⟩
 · intro y hy
   rcases hy with hyS | (rfl | rfl)
   · exact hSsub y (by simpa using hyS)
   · simp
   · rw [Nat.and_self]
end CoreTheory
section Packed
end Packed
noncomputable section FastEval
def chk (Q:List (ℕ×ℕ)) (mz K H1 H2 ph2 H3 ph3:ℕ):Bool :=
 let tm:=Nat.land T mz
 let fm:=Nat.xor mz tm
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (let tBits:=a6 tm
     let fBits:=a6 fm
     let mode:=false
     let dom:=bif mode then tm else fm
     let bits:=bif mode then fBits else tBits
     let P:=Q.map Prod.fst
     let g:=pL (Q.map fun _=>8)
     let B:=pL (Q.map fun e=>8 + (K - e.2))
     let v:=Q5 mode dom P mz rawP
     za0 v fun v=>za2 bits fun bits=>st dom fun dom=>st tm fun tm=>st fm fun fm=>st g fun g=>st B fun B =>
      i7 mode dom bits v fun xs =>
       g6 g K xs 0 B (fun z acc=>Y4 mode dom tm fm g K H1 H2 ph2 H3 ph3 bits z acc))
    true (u7 rawP mz tm))
   true (Nat.beq tm mz))
  true (Nat.beq tm 0)
end FastEval
section Soundness
lemma K4 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=Nat.land T mz) (hfm_eq:fm=Nat.xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,N4 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 have htm_lt:tm < 2 ^ a8:=by rw [htm_eq];exact lt_of_le_of_lt Nat.and_le_right hmz
 simp only [N4,Bool.cond_false]
 have hbits:∀ b∈a6 tm,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>by
  obtain ⟨t,_,ht,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,ht,rfl⟩
 have hset:∅ ∪ {t | (1<<<t)∈a6 tm}={t | tm.testBit t=true}:=by
  ext t;simp only [Set.empty_union,Set.mem_ofPred_eq,t5 tm]
  constructor
  · rintro ⟨i,_,hi,he⟩
    have:t=i:=by
     have:=congrArg (fun n=>n.testBit t) he
     rw [b9,b9] at this;simpa using this
    exact this▸hi
  · intro ht;exact ⟨t,C4 htm_lt ht,ht,rfl⟩
 have haux':∀ w∈v,w.aux=c6 false fm w.tt:=haux
 obtain ⟨ufs,hbu,hok⟩:=H0 hrep haux' hcov (a6 tm) ∅ [] (fun ufs=>B3 ufs v k) hbits ⟨by simp,by simp⟩
 simp only [hbu];rw [hset] at hok
 exact O5 hok v k fun w hw=>⟨hrep.mem.2 ⟨w,hw,rfl⟩,haux w hw⟩
lemma j0 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=Nat.land T mz) (hfm_eq:fm=Nat.xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,i7 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 obtain ⟨xs,heq,hmap,hok⟩:=K4 hmz htm_eq hfm_eq false rfl hrep haux hcov k
 refine ⟨xs,?_,hmap,hok⟩
 rw [← heq]
 simp only [i7,N4,Bool.cond_false]
 have haux_sub:∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true:=fun w hw f hf=>by
  rw [haux w hw,l8] at hf;simp only [Bool.cond_false,Bool.and_eq_true] at hf;exact hf.1
 have heq1:=I1 fm v haux_sub (a6 tm) [] (fun ufs=>B3 ufs v k)
 rw [← heq1]
 cases r5 fm (a6 tm) v [] with
 | none=>rfl
 | some ufs=>dsimp only;exact T4 ufs v k
lemma b7 {mz tm:ℕ} (htm:tm=T&&&mz) {f:ℕ} (hf:(mz^^^tm).testBit f=true):tm.testBit f=false:=by
 rw [Nat.testBit_xor] at hf
 cases h:tm.testBit f
 · rfl
 · have hmz:mz.testBit f=true:=by rw [htm,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
   rw [hmz,h] at hf;simp at hf
lemma zb7 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {v:List W} {xs:List X} {S:Finset ℕ} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hm:Min R mz tm k' S) (hx:k' ≤ S.card) (htwo:o9 xs):NK R mz tm k' S:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf =>
  b7 htm (hfm▸hf)
 have hmemS:∀ a∈xs,a.w.tt∈S:=fun a ha =>
  hrep.mem.2 ⟨a.w,hmap▸List.mem_map_of_mem ha,rfl⟩
 obtain ⟨w1,w2,w3,w4,hw1,hw2,hw3,hw4,_,_,_,_,hh12,hh34,n12,n34,n13,n14,n23,n24⟩:=htwo
 have av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S/\q∈S/\p≠q/\p≠a/\q≠a/\Ht tm fm S p q:=by
  intro a _
  by_cases h1:a=w1.w.tt\/a=w2.w.tt
  · have ha3:w3.w.tt≠a:=by rcases h1 with rfl | rfl;exacts [n13.symm,n23.symm]
    have ha4:w4.w.tt≠a:=by rcases h1 with rfl | rfl;exacts [n14.symm,n24.symm]
    exact ⟨w3.w.tt,w4.w.tt,hmemS w3 hw3,hmemS w4 hw4,n34,ha3,ha4,n6 (hxok w3 hw3) (hxok w4 hw4) hh34⟩
  · push Not at h1
    exact ⟨w1.w.tt,w2.w.tt,hmemS w1 hw1,hmemS w2 hw2,n12,h1.1.symm,h1.2.symm,n6 (hxok w1 hw1) (hxok w2 hw2) hh12⟩
 have kb:∀ d a b S1 k0,k'=k0 + 1->Bi R d a b S S1->Live R mz tm k0 S1 ->
  ∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hfS:op d a b∉insert a (insert b U):=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
  have hf:op d a b∉U:=fun h=>hfS (by simp [h])
  have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
  rw [Finset.card_insert_of_notMem hf] at h1
  rw [eS,Finset.card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have mapU:∀ {u t0 f0},u≠a->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
   Uq (insert (op d a b) U) (if u=b then op d a b else u) t0 f0:=by
   intro u t0 f0 hua htf hu
   have hres:=X6 htf.1 (hfm_f f0 htf.2) hl (fun e=>absurd e hua) (fun _=>hbU) hu
   have eif:(if u=a\/u=b then op d a b else u)=(if u=b then op d a b else u):=by
    by_cases hub:u=b <;> simp [hua,hub]
   rwa [eif] at hres
  have hht':Ht tm fm (insert (op d a b) U) (if p=b then op d a b else p) (if q=b then op d a b else q):=by
   obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
   exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa tf1 u1,mapU hqa tf2 u2⟩,
    ⟨f0,t1,t2,tf3,tf4,mapU hpa tf3 u3,mapU hqa tf4 u4⟩⟩
  have mp:(if p=b then op d a b else p)∈insert (op d a b) U:=by
   rw [eS,Finset.mem_insert] at hp;split_ifs with hpb
   · simp
   · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
  have mq:(if q=b then op d a b else q)∈insert (op d a b) U:=by
   rw [eS,Finset.mem_insert] at hq;split_ifs with hqb
   · simp
   · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
  have hne:(if p=b then op d a b else p)≠(if q=b then op d a b else q):=by
   rw [eS,Finset.mem_insert] at hp hq
   split_ifs with r s s
   · exact absurd (r.trans s.symm) hpq
   · intro e;exact hf (e▸hq.resolve_left s)
   · intro e;exact hf (e.symm▸hp.resolve_left r)
   · exact hpq
  have k1:=h3 _ mp _ mq hne hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
 intro d a b S1 k0 hk' hb hl
 by_contra hc
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl (by rw [← hk'];exact hm.2) (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hs1:=(hb.min hl (by rw [← hk'];exact hm.2)).size
 have hcS1:S1.card=U.card + 1:=by rw [e2,Finset.card_insert_of_notMem hf]
 by_cases ha:a∈U
 · by_cases hbU:b∈U
   · have:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
     rw [this] at hx;omega
   · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
 · by_cases hbU:b∈U
   · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,o0]) hbU ha
   · have:S.card=U.card + 2:=by rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
     omega
lemma M2 {mz tm fm k0:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hm:Min R mz tm (k0 + 1) S) (hb:Bi R d a b S S1) (hl:Live R mz tm k0 S1) (hcard:S.card=k0 + 1) (haS1:a∈S1) (hbS1:b∉S1) (hav:b6 tm fm S a):False:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hba:op d a b≠a:=fun e=>hfS (by rw [e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at haS1;exact haS1.resolve_left hba.symm
 have hbU:b∉U:=fun h=>hbS1 (by rw [e2];simp [h])
 have eS:S=insert b U:=by rw [e1,Finset.insert_comm,Finset.insert_eq_of_mem haU]
 obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
 rw [e2,Finset.card_insert_of_notMem hf] at h1
 rw [eS,Finset.card_insert_of_notMem hbU] at hcard
 obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=hav
 have mapU:∀ {u t0 f0},u≠a->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
  Uq (insert (op d a b) U) (if u=b then op d a b else u) t0 f0:=by
  intro u t0 f0 hua htf hu
  have hres:=X6 htf.1 (hfm_f f0 htf.2) (e2▸hl) (fun e=>absurd e hua) (fun _=>hbU) hu
  have eif:(if u=a\/u=b then op d a b else u)=(if u=b then op d a b else u):=by
   by_cases hub:u=b <;> simp [hua,hub]
  rwa [eif] at hres
 have hht':Ht tm fm S1 (if p=b then op d a b else p) (if q=b then op d a b else q):=by
  rw [e2];rw [e1] at hh
  obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
  exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa tf1 u1,mapU hqa tf2 u2⟩,
   ⟨f0,t1,t2,tf3,tf4,mapU hpa tf3 u3,mapU hqa tf4 u4⟩⟩
 have mp:(if p=b then op d a b else p)∈S1:=by
  rw [e2];rw [eS,Finset.mem_insert] at hp;split_ifs with hpb
  · simp
  · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
 have mq:(if q=b then op d a b else q)∈S1:=by
  rw [e2];rw [eS,Finset.mem_insert] at hq;split_ifs with hqb
  · simp
  · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
 have hne:(if p=b then op d a b else p)≠(if q=b then op d a b else q):=by
  rw [eS,Finset.mem_insert] at hp hq
  split_ifs with r s s
  · exact absurd (r.trans s.symm) hpq
  · intro e;exact hf (e▸hq.resolve_left s)
  · intro e;exact hf (e.symm▸hp.resolve_left r)
  · exact hpq
 have k1:=h3 _ mp _ mq hne hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
lemma T6 {mz tm fm k0:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hm:Min R mz tm (k0 + 1) S) (hb:Bi R d a b S S1) (hl:Live R mz tm k0 S1) (hcard:S.card=k0) (haS1:a∈S1) (hbS1:b∈S1) (hav:A2 tm fm S a b):False:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hba:op d a b≠a:=fun e=>hfS (by rw [e,e1];simp)
 have hbb:op d a b≠b:=fun e=>hfS (by rw [e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at haS1;exact haS1.resolve_left hba.symm
 have hbU:b∈U:=by rw [e2,Finset.mem_insert] at hbS1;exact hbS1.resolve_left hbb.symm
 have eS:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
 obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
 rw [e2,Finset.card_insert_of_notMem hf] at h1
 rw [eS] at hcard
 obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hpb,hqb,hh⟩:=hav
 have mapU:∀ {u t0 f0},u≠a->u≠b->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
  Uq (insert (op d a b) U) u t0 f0:=by
  intro u t0 f0 hua hub htf hu
  have hres:=X6 htf.1 (hfm_f f0 htf.2) (e2▸hl) (fun e=>absurd e hua) (fun e=>absurd e hub) hu
  rwa [ite_eq_right (by rintro (rfl | rfl);exacts [hua rfl,hub rfl])] at hres
 have hht':Ht tm fm S1 p q:=by
  rw [e2];rw [e1] at hh
  obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
  exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa hpb tf1 u1,mapU hqa hqb tf2 u2⟩,
   ⟨f0,t1,t2,tf3,tf4,mapU hpa hpb tf3 u3,mapU hqa hqb tf4 u4⟩⟩
 have mp:p∈S1:=by rw [e2];rw [eS] at hp;simp [hp]
 have mq:q∈S1:=by rw [e2];rw [eS] at hq;simp [hq]
 have k1:=h3 _ mp _ mq hpq hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
lemma o1 {mode:Bool} (hmode:mode=false) {mz tm fm k k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hT0:tm≠0) (hT1:tm≠mz) {v:List W} {xs:List X} {S:Finset ℕ} (hrep:Rep v S) (hsub:∀ w∈v,w.tt&&&mz=w.tt) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hm:Min R mz tm k' S) (hk:k' ≤ k):∃ y v1 v2,(∀ F:ℕ->ℕ->ℕ->Bool,v0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) (k + 1) v.length xs F=F y v1 v2)/\(y=0\/(y=1/\v.length=k/\NK R mz tm k' S))/\(v.length=k->y=0->∀ x∈S,b8 v1 v2 x=false->b6 tm fm S x):=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 have hsz:=hm.size
 have hcard:=hrep.card
 have hndX:(xs.map (fun a=>a.w.tt)).Nodup:=by
  have:xs.map (fun a=>a.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hrep.1
 have hxs_nd:xs.Nodup:=List.Nodup.of_map _ hndX
 have hpwX:xs.Pairwise (fun a b=>a.w.tt≠b.w.tt):=List.pairwise_map.1 hndX
 have hmemS:∀ a∈xs,a.w.tt∈S:=fun a ha=>hrep.mem.2 ⟨a.w,hmap▸List.mem_map_of_mem ha,rfl⟩
 have hSsub:∀ x∈S,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hx;exact hsub w hwv
 have hTmz:tm&&&mz=tm:=by rw [htm,Nat.and_assoc,Nat.and_self]
 have h0S:0∉S:=(Min.proper hTmz hT0 hT1 hSsub hm).1
 have e:∀ F:ℕ->ℕ->ℕ->Bool,v0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) (k + 1) v.length xs F =
  bif Nat.beq v.length (k + 1) then (bif S9 xs [] then false else bif y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] xs then F 0 1 1 else false) else
  bif Nat.beq (v.length + 1) (k + 1) then
   E8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) xs
    (fun v1 v2=>F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] else
  bif Nat.beq (v.length + 2) (k + 1) then
   (bif G4 mode (bif mode then a6 fm else a6 tm) xs then F 0 1 1 else false) else
  bif Nat.beq (v.length + 3) (k + 1) then
   (bif G3 mode (bif mode then a6 fm else a6 tm) xs then F 0 1 1 else false) else
  F 0 1 1:=by
  intro F;unfold v0;simp only [bR]
 have triv_vc:∀ x∈S,b8 1 1 x=false->b6 tm fm S x:=fun x _ h=>by simp [b8] at h
 cases h1:Nat.beq v.length (k + 1) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hrect:S9 xs []=false:=by
   obtain ⟨x,f,q1,q2,q3⟩:=Q4 (fun _ h=>h) hfm_f hm.1 hm.2
   refine N7 (hpwX.imp_of_mem fun {a b} ha hb hab _ _=>?_) (by simp)
   cases hh:j8 b a with
   | false=>rfl
   | true =>
    have hcol:=q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh)
    have ca:=q2 a.w.tt (hmemS a ha);have cb:=q2 b.w.tt (hmemS b hb);omega
  have hj0t:y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] xs=true:=by
   obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
   have hj0:j=0:=by omega
   subst hj0
   have hKP0:k7 tm fm S ∅ false 0 f env col Pi :=
    ⟨hKS,fun h=>Bool.noConfusion h,fun x hx _=>Or.inl (Nat.eq_zero_of_le_zero (hKS.lab x hx))⟩
   exact u6 hKP0 hrep hmap hxok haux (by simp) (by simp) (fun u hu=>⟨hu,by simp⟩)
    (fun y hy _=>by obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hy;obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hmap.symm▸hw);exact ⟨u,hu,rfl⟩)
  exact ⟨0,1,1,fun F=>by rw [e,h1,hrect,hj0t];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
 | false =>
  cases h2:Nat.beq (v.length + 1) (k + 1) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
   have hj1:j ≤ 1:=by omega
   have hKS1:KS tm fm S 1 f env col Pi :=
    ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj1⟩
   have hinj:∀ e1∈xs,∀ e2∈xs,e1.w.tt=e2.w.tt->e1=e2:=k9 hndX
   have hrefl:∀ e∈xs,e.x≠0->j8 e e=true:=fun e he=>M4 (hxok e he)
   obtain ⟨cs,hcs_eq,hcs_ok,hcs_disj,hcs_cov⟩:=A1 (col:=col) xs [] []
    (fun w hw=>hKS1.lab w.w.tt (hmemS w hw))
    (fun e1 h1 e2 h2=>hinj e1 (by simpa using h1) e2 (by simpa using h2))
    (fun e he=>hrefl e (by simpa using he))
    (by simp) (by simp [g7]) (by simp) (by simp)
    (hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
     hKS1.ht_ne (hmemS b hb) (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh))
   rw [List.append_nil] at hcs_ok hcs_cov
   have hfr_sub:∀ e∈e5 xs,e∈xs:=fun e he=>(l7.1 he).1
   obtain ⟨q1,q2,q3,q4,_,q6,q7⟩:=A8 cs (e5 xs) [] hfr_sub hcs_ok hcs_disj (by simp) (by simp [g7]) (by simp)
   set pr:=A9 cs (e5 xs) []
   have hall1:∀ e∈xs,e∈pr.1\/e∈([]:List X)\/e∈([]:List X)\/∃ cm∈pr.2,e∈cm.a\/e∈cm.b:=by
    intro e he
    by_cases hx0:e.x=0
    · exact Or.inl (q2 e (l7.2 ⟨he,hx0⟩))
    · obtain ⟨cm,hcm,hecm⟩:=hcs_cov e he hx0
      by_cases hcb:cm.b=[]
      · rcases hecm with ha | hb
        · exact Or.inl (q3 cm hcm hcb e ha)
        · rw [hcb] at hb;simp at hb
      · exact Or.inr (Or.inr (Or.inr ⟨cm,q4 cm hcm hcb,hecm⟩))
   have hKP1:k7 tm fm S ∅ true 1 f env col Pi :=
    ⟨hKS1,fun _=>le_rfl,fun x hx _=>by
     have:=hKS1.lab x hx;by_cases h0:col x=0;exact Or.inl h0;exact Or.inr ⟨rfl,by omega⟩⟩
   have hcm_eq:∀ cm∈pr.2,v6 xs (fun z=>if col z=0 then 0 else 1) cm:=fun cm hcm=>by
    obtain ⟨⟨κ,hκ,hca,hcb⟩,ha,hb⟩:=(q6 cm hcm).1
    refine ⟨⟨κ,hκ,fun e he=>?_,fun e he=>?_⟩,ha,hb⟩
    · refine ⟨(hca e he).1,(hca e he).2.1,?_⟩
      have:=hKS1.lab e.w.tt (hmemS e (hca e he).1);have:=(hca e he).2.2;dsimp only;split_ifs <;> omega
    · refine ⟨(hcb e he).1,(hcb e he).2.1,?_⟩
      have:=hKS1.lab e.w.tt (hmemS e (hcb e he).1);have:=(hcb e he).2.2;dsimp only;split_ifs <;> omega
   have hbip:c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] pr.1 pr.2 0 0 [] []=true :=
    m2 hKP1 hrep hmap hxok haux (by simp) (by simp)
     (fun u hu=>⟨hu,by simp⟩) q1 pr.2 0 0 [] [] hcm_eq (by simp) (by simp) hall1
     (fun y hy _=>by obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hy;obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hmap.symm▸hw);exact ⟨u,hu,rfl⟩)
     (fun _ h=>by simp at h) (fun _ h=>by simp at h)
   have hvc_spec:=E9 hmemS h0S hinj hrefl hxok q6 q7
   set vc:=u9 pr.2
   have hbh:∀ F:ℕ->ℕ->ℕ->Bool,
    E8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) xs
     (fun v1 v2=>F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] =
    F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq vc.1 0)) vc.1 vc.2:=fun F=>by
    unfold E8
    rw [hcs_eq]
    dsimp only [pr]
    cases hpr2:pr.2 with
    | nil=>simp only [vc,hpr2,u9]
    | cons _ _ =>
     dsimp only
     rw [← hpr2,hbip]
   rcases hvc_spec with ⟨hvc0,htwo⟩ | ⟨hvcne0,hav⟩
   · refine ⟨1,vc.1,vc.2,fun F=>?_,Or.inr ⟨rfl,by omega,zb7 htm hfm hrep hmap hxok hm (by omega) htwo⟩,fun _ h=>by omega⟩
     rw [e,h1,h2];simp only [Bool.cond_false,Bool.cond_true,hbh,hvc0];rfl
   · have hbeq0:Nat.beq vc.1 0=false:=Bool.eq_false_iff.2 fun h=>hvcne0 (Nat.eq_of_beq_eq_true h)
     refine ⟨0,vc.1,vc.2,fun F=>?_,Or.inl rfl,fun _ _=>hav⟩
     rw [e,h1,h2];simp only [Bool.cond_false,Bool.cond_true,hbh,hbeq0]
  | false =>
   cases h3:Nat.beq (v.length + 2) (k + 1) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3
    obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
    have hj2:j ≤ 2:=by omega
    have hKS2:KS tm fm S 2 f env col Pi :=
     ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj2⟩
    obtain ⟨sj1,sj2,sj3,sj4,_,_⟩:=z9 xs xs [] [] hxs_nd List.nodup_nil (by simp)
    set pr:=p5 xs xs [] []
    have ha3:z8 mode (bif mode then a6 fm else a6 tm) pr.2 pr.1 [] [] 0 0 [] 0 0=true :=
     K2 hKS2 hmode hrep hmap hxok haux (fun e he=>(sj3 e he).elim id (by simp))
      pr.1 [] [] 0 0 [] 0 0 sj1 (fun e he=>(sj2 e he).elim id (by simp))
      (by simp) (by simp) (by simp) (by simp)
      (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he))
      (fun _ h=>by simp at h) (fun _ h=>by simp at h)
      (fun _ h=>by simp at h) (fun _ h=>by simp at h)
    have hkw3:G4 mode (bif mode then a6 fm else a6 tm) xs=true:=ha3
    exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,hkw3];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
   | false =>
    cases h4:Nat.beq (v.length + 3) (k + 1) with
    | false=>exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,h4];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4
     obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
     have hj3:j ≤ 3:=by omega
     have hKS3:KS tm fm S 3 f env col Pi :=
      ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj3⟩
     obtain ⟨sj1,sj2,sj3,sj4,_,_⟩:=z9 xs xs [] [] hxs_nd List.nodup_nil (by simp)
     set pr:=p5 xs xs [] []
     have ha4:w5 mode (bif mode then a6 fm else a6 tm) pr.2 pr.1 [] [] 0 0 [] 0 0 [] 0 0=true :=
      K1 hKS3 hmode hrep hmap hxok haux (fun e he=>(sj3 e he).elim id (by simp))
       pr.1 [] [] 0 0 [] 0 0 [] 0 0 sj1 (fun e he=>(sj2 e he).elim id (by simp))
       (by simp) (by simp) (by simp) (by simp) (by simp)
       (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he))
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
     have hkw4:G3 mode (bif mode then a6 fm else a6 tm) xs=true:=ha4
     exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,h4,hkw4];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
structure Ctx (mode:Bool) (dom mz tm fm g:ℕ) (P:List ℕ):Prop where
 hmode:mode=false
 hmz:mz < 2 ^ a8
 htm:tm=T&&&mz
 hfm:fm=mz^^^tm
 hdom:dom=bif mode then tm else fm
 hT0:tm≠0
 hT1:tm≠mz
 hP:∀ j < P.length,P.getD j 0&&&mz=P.getD j 0/\tm&&&P.getD j 0≠0/\tm&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>8)
lemma K0 {mode:Bool} {dom mz tm fm g k k':ℕ} {P:List ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (X:Ctx (T := T) mode dom mz tm fm g P) (hr:Rep v S) (hw:∀ w∈v,WOk P w) (hc:Cl P tm k b S) (hm:Min R mz tm k' S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj
 obtain ⟨_,p2,p3⟩:=X.hP j hj
 have hcnt_card:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (fun w=>w.c.testBit (4 * j))).length:=by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [l5,ih,List.filter_cons,fl]
    cases w.c.testBit (4 * j) <;> simp;omega
  rw [e,← List.length_map W.tt,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const p2 p3
 have hqb:¬ q + b j < k:=fun h=>hc j hj q h hs
 omega
lemma X4 {mode:Bool} {dom mz tm fm g k k' z:ℕ} {P:List ℕ} {v:List W} {S:Finset ℕ} (X:Ctx (T := T) mode dom mz tm fm g P) (hr:p4 mode dom mz P tm k z v S) (hm:Min R mz tm k' S) (hk:k' ≤ k):Nat.beq (Nat.land z g) g=true:=by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=K0 X hr.rep hr.wok hc hm hk
 change (z&&&g == g)=true
 rw [beq_iff_eq,hz,X.hg,x9 (fun j hj=>by have:=hb j hj;omega)]
 intro j hj;have:=hle j hj;omega
lemma M8 {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (X:Ctx (T := T) mode dom mz tm fm g P) {f:ℕ->List W->Bool} {z k k':ℕ} {r:List W} {S:Finset ℕ} {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r) (hr:p4 mode dom mz P tm k z r S) (hm:Min R mz tm k' S) (hk:k' ≤ k) (h:M9 f g mk z=false):f z r=false:=by
 simp only [M9,d9,X4 X hr hm hk,hmk] at h
 exact h
lemma D9 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R false ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (Nat.land ax.x c.tt) ax.x=true:=by
 change (ax.x&&&c.tt == ax.x)=true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq;intro t
 rw [Nat.testBit_and]
 cases hx:ax.x.testBit t
 · simp
 · simp only [Bool.true_and]
   obtain ⟨f,htf,huq⟩:=(hax.1 t).1 hx
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h1:=hsep.1
     change (ax.w.tt&&&c.tt).testBit t=true at h1
     rw [Nat.testBit_and,Bool.and_eq_true] at h1;exact h1.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
lemma G8 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R true ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (Nat.land ax.y c.tt) 0=true:=by
 change (ax.y&&&c.tt == 0)=true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq;intro f
 rw [Nat.testBit_and,Nat.zero_testBit]
 cases hy:ax.y.testBit f
 · simp
 · simp only [Bool.true_and]
   obtain ⟨t,htf,huq⟩:=(hax.2 f).1 hy
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h2:=hsep.2
     change (ax.w.tt|||c.tt).testBit f=false at h2
     rw [Nat.testBit_or,Bool.or_eq_false_iff] at h2;exact h2.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
lemma z7 {mode:Bool} {dom mz tm fm:ℕ} {bits:List ℕ} {f:ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v r0:List W} {xs:List X} {a c:W} {oa oc:Bool} {d':Bool} (hmode:mode=false) (hdom:dom=bif mode then tm else fm) (htm:tm=T&&&mz) (h:Y0 mode dom tm fm bits f g e n v1 v2 z v xs a c oa oc (h9 mode dom d' a c).tt (h9 mode dom d' a c).a (h9 mode dom d' a c).b=false) (hnea:(h9 mode dom d' a c).tt≠a.tt) (hnec:(h9 mode dom d' a c).tt≠c.tt) (hg:Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true) (hd0:¬ Dom tm fm 0 (h9 mode dom d' a c).tt) (hdm:¬ Dom tm fm mz (h9 mode dom d' a c).tt) (haux:∀ w∈v,w.aux=c6 mode dom w.tt) (hdv:∀ w∈v,¬ Dom tm fm w.tt (h9 mode dom d' a c).tt) (hins:∀ h,ins (h9 mode dom d' a c) v h=h r0):W8 (G9 f g) mode dom bits e n v1 v2 (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) a.c c.c a.tt c.tt oa oc xs (fun h=>h r0)=false:=by
 subst hmode;simp only [Bool.cond_false] at hdom;subst dom
 have ec:Nat.lor (h9 false fm d' a c).a (h9 false fm d' a c).b=(h9 false fm d' a c).c:=by cases d' <;> rfl
 have hba:Nat.beq (h9 false fm d' a c).tt a.tt=false:=Bool.eq_false_iff.2 fun q=>hnea (Nat.eq_of_beq_eq_true q)
 have hbc:Nat.beq (h9 false fm d' a c).tt c.tt=false:=Bool.eq_false_iff.2 fun q=>hnec (Nat.eq_of_beq_eq_true q)
 have hb0:Nat.beq (Nat.land (h9 false fm d' a c).tt tm) 0=false:=by
  refine Bool.eq_false_iff.2 fun h'=>hd0 ⟨fun t ht htt=>?_,fun _ _ _=>Nat.zero_testBit _⟩
  have e:=congrArg (fun n=>n.testBit t) (Nat.eq_of_beq_eq_true h')
  change ((h9 false fm d' a c).tt&&&tm).testBit t=(0:ℕ).testBit t at e
  rw [Nat.testBit_and,Nat.zero_testBit,ht,htt] at e;simp at e
 have hbm:Nat.beq (Nat.xor fm (Nat.land (h9 false fm d' a c).tt fm)) 0=false:=by
  refine Bool.eq_false_iff.2 fun h'=>hdm ⟨fun t ht _=>?_,fun f hf htf=>?_⟩
  · rw [htm,Nat.testBit_and,Bool.and_eq_true] at ht;exact ht.2
  · have e:=congrArg (fun n=>n.testBit f) (Nat.eq_of_beq_eq_true h')
    change (fm^^^((h9 false fm d' a c).tt&&&fm)).testBit f=(0:ℕ).testBit f at e
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.zero_testBit,hf,htf] at e;simp at e
 have hdv':=D3 haux hdv
 have hput:put (h9 false fm d' a c).tt (Nat.xor fm (Nat.land (h9 false fm d' a c).tt fm))
  (h9 false fm d' a c).a (h9 false fm d' a c).b (h9 false fm d' a c).c v=fun h=>h r0 :=
  funext fun hh=>(za8 hh).trans (hins hh)
 unfold Y0 at h;simp only [d9,bR,hba,hbc,ec,Bool.cond_false] at h
 have hg':Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (h9 false fm d' a c).c) g) g=true:=hg
 rw [hg',Bool.cond_true,hb0,Bool.cond_false,hbm,Bool.cond_false,hdv',Bool.cond_false,hput] at h
 exact h
section SoundSearch
variable {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (Xctx:Ctx (T := T) mode dom mz tm fm g P)
include Xctx
lemma N0 {k k' z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hb:Bi R d' a.tt c.tt S S') (hl:Live R mz tm k' S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.tt∈S')) (hkc:kc=decide (c.tt∈S')) (hsh:Shape (h9 mode dom d' a c) a c v ka kc r):p4 mode dom mz P tm k (z + (a.c&&&c.c) - (h9 mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S'/\Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
 obtain ⟨b,hb31,hcl,hz⟩:=hs.bud
 have hle:=K0 Xctx hs.rep hs.wok hcl hm (by omega)
 have hab:a.tt≠c.tt:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(h9 mode dom d' a c).tt∉S:=fun h=>hfr (k8 _ _ (by simpa [h9] using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:WOk P (h9 mode dom d' a c):=za9 d' wa wc
 have hrep:Rep r S':=by
  refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      · rintro rfl;rw [hka,e2];simp [h]
      · rintro rfl;rw [hkc,e2];simp [h]
  · rintro (h | ⟨h,f1,f2⟩)
    · exact Or.inl h
    · rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      · have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      · have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      · exact Or.inr h
 have hsub:∀ w∈r,w.tt&&&mz=w.tt:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  · change op d' a.tt c.tt&&&mz=op d' a.tt c.tt
    rw [r7,hs.sub a ha,hs.sub c hc]
  · exact hs.sub w h
 have haux:∀ w∈r,w.aux=c6 mode dom w.tt:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  · rfl
  · exact hs.aux w h
 have hwok:∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e▸wo) (hs.wok w)
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P tm k b' S':=by
  intro j hj q hq hsol
  have hl1:=hle j hj;have h2:=Q3 ha hc hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (4 * j)=true\/c.c.testBit (4 * j)=true
  · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1 ≤ max (fl a j) (fl c j):=by rcases hkill with h | h <;> simp [fl,h]
    have:=G6 a j;have:=G6 c j;omega
  · push Not at hkill
    refine hcl j hj (q + 1) ?_ (hb.im hsol)
    have e1:fl a j=0:=by simp [fl,hkill.1]
    have e2:fl c j=0:=by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=K0 Xctx hrep hwok hcl' hmin hk
 have num:∀ j < P.length,1 ≤ 8 + b j - cnt v j + fl a j * fl c j/\fl (h9 mode dom d' a c) j ≤ 1 /\
  8 ≤ 8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j /\
  8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j < 16 /\
  8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=8 + b' j - cnt r j:=by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=Q3 ha hc hab j;have q4:=hb31 j hj
  have q5:=hsh.cnt j;have q6:=G6 a j;have q7:=G6 c j;have q8:=G6 (h9 mode dom d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (h9 mode dom d' a c) j=fo at *
  interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
 have e1:z + (a.c&&&c.c) - (h9 mode dom d' a c).c=pk P.length (fun j=>8 + b j - cnt v j + fl a j * fl c j - fl (h9 mode dom d' a c) j):=by
  rw [hz,zb4 wa,Q2 wo,W0,J2]
  intro j hj;have:=num j hj;omega
 refine ⟨⟨hrep,hsub,haux,hwok,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb31 j hj;simp only [b'];omega
 · rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
    cases ka
    · exact (P5 P.length).symm
    · exact Q2 wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
    cases kc
    · exact (P5 P.length).symm
    · exact Q2 wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka <;> simp [G6]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc <;> simp [G6]
   rw [ea,ec,J2,J2]
   · exact p7 fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · change ((z + (a.c&&&c.c) - (h9 mode dom d' a c).c)&&&g == g)=true
   rw [beq_iff_eq,e1,Xctx.hg,x9 (fun j hj=>(num j hj).2.2.2.1)]
   intro j hj;exact (num j hj).2.2.1
lemma f5 {f:ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {ax cx:X} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ x∈S,b8 v1 v2 x=false->b6 tm fm S x) (hk2:n < e->e=k + 1) (hb:Bi R d' ax.w.tt cx.w.tt S S') (hl:Live R mz tm k' S') (ha:ax.w∈v) (hc:cx.w∈v) (hax:w7 tm fm S ax) (hcx:w7 tm fm S cx) (hp:x5 e n (Y0 mode dom tm fm (bif mode then a6 fm else a6 tm) f g e n v1 v2 z v xs) ax.w cx.w (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false):∃ z' r,f z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,w=h9 mode dom d' ax.w cx.w\/w∈v:=by
 subst hn
 set a:=ax.w;set c:=cx.w
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hop_tt:(h9 mode dom d' a c).tt=op d' a.tt c.tt:=rfl
 have hosS:∀ w∈v,w.tt≠(h9 mode dom d' a c).tt:=fun w hw e'=>hfr (by
  rw [← hop_tt,← e'];exact k8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have hSsub:∀ x∈S,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,hwv,rfl⟩:=hs.rep.mem.1 hx;exact hs.sub w hwv
 have hd0:¬ Dom tm fm 0 (h9 mode dom d' a c).tt:=fun hd =>
  bi_no_dom Xctx.htm Xctx.hfm hSsub hb hl hm.2 (by simp [C]) hd
 have hdm:¬ Dom tm fm mz (h9 mode dom d' a c).tt:=fun hd =>
  bi_no_dom Xctx.htm Xctx.hfm hSsub hb hl hm.2 (by simp [C]) hd
 have hdv:∀ w∈v,¬ Dom tm fm w.tt (h9 mode dom d' a c).tt:=fun w hw hd =>
  bi_no_dom Xctx.htm Xctx.hfm hSsub hb hl hm.2 (k8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩)) hd
 obtain ⟨r0,hr0,hins⟩:=W9 (h9 mode dom d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=J1 hosS hr0 hs.rep.1 ha hc hb.1
 set oa:=bif d' then Nat.beq (Nat.land ax.y c.tt) 0 else Nat.beq (Nat.land ax.x c.tt) ax.x
 set oc:=bif d' then Nat.beq (Nat.land cx.y a.tt) 0 else Nat.beq (Nat.land cx.x a.tt) cx.x
 have fa:a.tt∉S'->oa=true:=fun h=>by
  cases d'
  · exact D9 Xctx.htm Xctx.hfm hax hb hl h
  · exact G8 Xctx.htm Xctx.hfm hax hb hl h
 have fc:c.tt∉S'->oc=true:=fun h=>by
  cases d'
  · exact D9 Xctx.htm Xctx.hfm hcx hb.symm hl h
  · exact G8 Xctx.htm Xctx.hfm hcx hb.symm hl h
 have hnea:(h9 mode dom d' a c).tt≠a.tt:=(hosS a ha).symm
 have hnec:(h9 mode dom d' a c).tt≠c.tt:=(hosS c hc).symm
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.tt∈S')->kc=decide (c.tt∈S')->Shape (h9 mode dom d' a c) a c v ka kc r ->
  r.length=S'.card/\p4 mode dom mz P tm k (z + (a.c&&&c.c) - (h9 mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
  ∀ w∈r,w=h9 mode dom d' a c\/w∈v:=by
  intro ka kc r h1 h2 h3
  have:=(N0 Xctx hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
  by_cases q1:a.tt∈S' <;> by_cases q2:c.tt∈S'
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
  · exact (N0 Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r) ->
  p4 mode dom mz P tm k z' r S'->(∀ w∈r,w=h9 mode dom d' a c\/w∈v) ->
  M9 f g mk z'=false->∃ z' r,f z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,w=h9 mode dom d' a c\/w∈v :=
  fun {z' r mk} h1 h2 h3 h4=>⟨z',r,M8 Xctx h1 h2 hmin hk h4,h2,h3⟩
 have hndX:(xs.map (fun u=>u.w.tt)).Nodup:=by
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hs.rep.1
 have hxsS:∀ u∈xs,u.w.tt∈S/\w7 tm fm S u:=fun u hu =>
  ⟨hs.rep.mem.2 ⟨u.w,hmap▸List.mem_map_of_mem hu,rfl⟩,hxok u hu⟩
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 Xctx.htm (Xctx.hfm▸hf)
 have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw=>Xctx.hdom▸hs.aux w hw
 by_cases q1:a.tt∈S' <;> by_cases q2:c.tt∈S'
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4
   have hlen:=s4.len;simp at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>by omega)) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hne2:v.length + 1=e->e4 a.tt c.tt xs []=true /\
    k4 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:S.card=k':=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hne:e4 a.tt c.tt xs [] with
      | true=>rfl
      | false =>
       exfalso
       exact T6 Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 (B2 xs [] hndX (by simp) hxsS (by simp) hne)
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=H5 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
      rw [Xctx.hdom];exact C1 hKP hs.rep hmap hxok haux'
   have hj12:v.length + 2=e->j9 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card + 1:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=H4 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
    rw [Xctx.hdom];exact C0 hKP hs.rep hmap hxok haux'
   exact fin (fun _=>rfl) c3 c4 (by rw [← m6];exact (v8 hmid).2.2.2 (by omega) hne2 hj12)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2
   have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvca:v.length=e->b8 v1 v2 a.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro heq
    obtain ⟨hlenk,havF⟩:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hvc:b8 v1 v2 a.tt with
      | true=>rfl
      | false =>
       exfalso
       exact M2 Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 (havF a.tt (hs.rep.mem.2 ⟨a,ha,rfl⟩) hvc)
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z5 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
      rw [Xctx.hdom];exact t9 hKP hs.rep hmap hxok haux'
   have hj1a:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z4 (fun _ h=>h) hfm_f hm hb hl hcardS q1 q2
    rw [Xctx.hdom];exact t8 hKP hs.rep hmap hxok haux'
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).2.1 (fc q2) (by omega) hvca hj1a)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3
   have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvcc:v.length=e->b8 v1 v2 c.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro heq
    obtain ⟨hlenk,havF⟩:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hvc:b8 v1 v2 c.tt with
      | true=>rfl
      | false =>
       exfalso
       exact M2 Xctx.htm Xctx.hfm hm hb.symm hl hcardS q2 q1 (havF c.tt (hs.rep.mem.2 ⟨c,hc,rfl⟩) hvc)
    · obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z5 (fun _ h=>h) hfm_f hm hb.symm hl hcardS q2 q1
      rw [Xctx.hdom];exact t9 hKP hs.rep hmap hxok haux'
   have hj1c:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro heq
    have hlenk:=hk2 (by omega)
    have hcardS:k' ≤ S.card:=by have:=hs.rep.card;omega
    obtain ⟨f0,env0,c0,Pi0,hKP⟩:=z4 (fun _ h=>h) hfm_f hm hb.symm hl hcardS q2 q1
    rw [Xctx.hdom];exact t8 hKP hs.rep hmap hxok haux'
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).2.2.1 (fa q1) (by omega) hvcc hj1c)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1
   have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).1 (fa q1) (fc q2))
lemma M0 {R:ℕ->ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi R d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:Cod R v) (hpor:ls0=0\/x=ls0\/y=ls0\/ls0 < op d' x y) (hp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) ls0 f g e n v1 v2 z v xs=false):∃ z' r,f (op d' x y) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [W4] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have hbi0:Bi Z0 d' ax.w.tt cx.w.tt S S':=hbi.rel fun _ _ _ _=>E5 _ _ _
 have hr0:ax.w.r=0\/cx.w.r=0:=by
  obtain ⟨_,_,_,_,hal⟩:=hbi
  rcases hal with h1 | h1
  · rcases hcod ax.w ha with h2 | h2;exact Or.inl h2;exact Or.inl (h2.trans h1)
  · rcases hcod cx.w hc with h2 | h2;exact Or.inr h2;exact Or.inr (h2.trans h1)
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 rcases J5 hp haxm hcxm hne hr0 with h | h
 · have h1:=F8 (F6 h d' mode dom) hpor
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hpor':ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0 < op d' cx.w.tt ax.w.tt:=by
    rw [o0];rcases hpor with h1 | h1 | h1 | h1;exacts [Or.inl h1,Or.inr (Or.inr (Or.inl h1)),Or.inr (Or.inl h1),Or.inr (Or.inr (Or.inr h1))]
   have h1:=F8 (F6 h d' mode dom) hpor'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
   change f (op d' cx.w.tt ax.w.tt) z' r=false at hf
   rw [o0] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma W6 {R:ℕ->ℕ} {lb:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hp:M1 mode dom tm fm (bif mode then a6 fm else a6 tm) lb f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [W5] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have har:ax.w.r≠0:=by rw [hcod ax.w ha];exact hxR
 have hcr:cx.w.r≠0:=by rw [hcod cx.w hc];exact hyR
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 have hlb':lb ≤ gkey ax.w.r cx.w.r d':=by rw [hcod ax.w ha,hcod cx.w hc];exact hlb
 rcases C7 hp (D2 haxm har) (D2 hcxm hcr) hne with h | h
 · obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (D7 h d' mode dom hlb')
   rw [hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hlb2:lb ≤ gkey cx.w.r ax.w.r d':=by rw [n8];exact hlb'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (D7 h d' mode dom hlb2)
   rw [n8,hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma D0 {R:ℕ->ℕ} {lb H:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hhb:hb H (gkey (R x) (R y) d')=true) (hp:o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [T3] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have har:ax.w.r≠0:=by rw [hcod ax.w ha];exact hxR
 have hcr:cx.w.r≠0:=by rw [hcod cx.w hc];exact hyR
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 have hlb':lb ≤ gkey ax.w.r cx.w.r d':=by rw [hcod ax.w ha,hcod cx.w hc];exact hlb
 have hhb':hb H (gkey ax.w.r cx.w.r d')=true:=by rw [hcod ax.w ha,hcod cx.w hc];exact hhb
 rcases C7 hp (D2 haxm har) (D2 hcxm hcr) hne with h | h
 · obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (B1 h d' mode dom hlb' hhb')
   rw [hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hlb2:lb ≤ gkey cx.w.r ax.w.r d':=by rw [n8];exact hlb'
   have hhb2:hb H (gkey cx.w.r ax.w.r d')=true:=by rw [n8];exact hhb'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (B1 h d' mode dom hlb2 hhb2)
   rw [n8,hcod ax.w ha,hcod cx.w hc] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
theorem O8:∀ (fuel:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:List W) (S:Finset ℕ),E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) fuel k ls0 z v=false->p4 mode dom mz P tm k z v S->Cod R v->∀ k' ≤ k,Canon mz tm R ls0 k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz S))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro R k ls0 z v S h;simp [E1] at h
 | succ fuel ih =>
  intro R k ls0 z v S h hs hcod k' hk hc hmin
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
      t3 mode dom tm fm (bif mode then a6 fm else a6 tm) ls0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) fuel k1) g e n v1 v2 z v xs)
   true (Nat.ble n 1))=false at h
  rw [d9,B4,bR] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hc.live.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at h
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at h
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok ⟨hc.live,hmin⟩ hk
   have hy:=(hFy _).symm.trans h
   simp only [d9] at hy
   cases hc with
   | stop hcard1 _ =>
    have:=hs.rep.card;omega
   | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
    obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
    have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
    have hSe:=NK.sizeB hs.rep.card ⟨hbi0.live hc1.live,hmin⟩ hk hbi0 hc1.live hyk
    have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩
     · exact ⟨by omega,hvc (by omega) rfl⟩
     · omega
    have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
    rw [← Xctx.hdom] at hy
    obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live hcod hpor hy
    have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>Or.inl e.2) (hcod w)
    exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2
lemma n5 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:List W} {xs:List X} {S:Finset ℕ} (hs:p4 mode dom mz P tm k z v S) (hcod:∀ w∈v,w.r=R w.tt) (hlen:2 ≤ v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) {k':ℕ} (hk:k' ≤ k) (hkK:k' ≤ K) (hlR:Live R mz tm k' S) (hmW:∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ)))) (hy:y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S)) (hvc:v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hnp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):False:=by
 have hmin2:∀ q < k',¬ Sol Z0 mz tm q (C mz S):=fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))
 have hcanon:=J6 k' R 0 S ⟨hlR,hmin2⟩ (zb0 R mz tm k' S)
 cases hcanon with
 | stop hcard1 _ =>
  have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
  obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
  have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
  have hSe:=NK.sizeB hs.rep.card ⟨hbi0.live hc1.live,hmin2⟩ hk hbi0 hc1.live hy
  have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
   rcases hy with rfl | ⟨rfl,hvk,_⟩
   · exact ⟨by omega,hvc (by omega) rfl⟩
   · omega
  have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
   rcases hy with rfl | ⟨rfl,hvk,_⟩ <;> omega
  obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin2⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live (fun w hw=>Or.inr (hcod w hw)) hpor hnp
  have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>Or.inl e.2) (fun h=>Or.inr (hcod w h))
  exact O8 Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2
theorem y4 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {K:ℕ}:∀ (fuel k lb z:ℕ) (v:List W) (S:Finset ℕ),A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) fuel k lb z v=false->p4 mode dom mz P tm k z v S->(∀ w∈v,w.r=R w.tt)->∀ k' ≤ k,k' ≤ K->LiveL R lb mz tm k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k lb z v S h;simp [A0] at h
 | succ fuel ih =>
  intro k lb z v S h hs hcod k' hk hkK hl hmW
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
      @Bool.rec (fun _=>Bool)
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       true
       (M1 mode dom tm fm (bif mode then a6 fm else a6 tm) lb (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) fuel k1) g e n v1 v2 z v xs))
   true (Nat.ble n 1))=false at h
  rw [d9,B4,bR] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 mz tm k' S:=⟨hl.toZ0,fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hl.toZ0.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at h
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at h
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy:=(hFy _).symm.trans h
   simp only [d9] at hy
   obtain ⟨hyO,hyP⟩:=or_false' hy
   rw [← Xctx.hdom] at hyO hyP
   rcases T7 hRle hRinj hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hlb,hbi,hl1⟩
   · exact n5 Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hvc hyP
   · obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
     have hSe:=NK.sizeB hs.rep.card hmin hk hbi hl1.toZ0 hyk
     have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
      rcases hyk with rfl | ⟨rfl,hvk,_⟩
      · exact ⟨by omega,hvc (by omega) rfl⟩
      · omega
     have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
      rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
     obtain ⟨z',r,hf,hst,hmem⟩:=W6 Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi hl1.toZ0 hcod ha hb' hlb hyO
     have hfr:R (op d a b)=0:=by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx=>?_)
      have hx':=hbi.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
     have hcod':∀ w∈r,w.r=R w.tt:=fun w hw=>by
      rcases hmem w hw with ⟨e1,e2⟩ | h'
      · rw [e1,e2,hfr]
      · exact hcod w h'
     exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (B5 hbi hmW)
lemma A6 {K H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S))/\(v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H3 (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph3 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
  (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
   v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
    st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       (Nat.beq ph3 1))
      true
      (o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H3 (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs))
  true (Nat.ble n 1))=false at htc
 rw [d9,B4,bR] at htc
 cases h0:Nat.ble v.length 1 with
 | true=>rw [h0] at htc;simp at htc
 | false =>
  rw [h0,Bool.cond_false] at htc
  have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
   hmin.1.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
  have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
   Xctx.hdom▸hs.aux w hw
  rw [Xctx.hdom] at htc
  obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
  rw [hxs] at htc
  obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
  have hy:=(hFy _).symm.trans htc
  simp only [d9] at hy
  obtain ⟨h1,h2⟩:=or_false' hy
  rw [← Xctx.hdom] at h1 h2
  refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,h1,fun hph=>?_⟩
  rw [bR,hph,Bool.cond_true] at h2;exact h2
lemma A7 {K H2 ph2 H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K7 mode dom tm fm g K H2 ph2 H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S))/\(v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H2 (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool) (K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) (k - 1)) (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1))) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph2 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
  (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
   v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
    st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       (Nat.beq ph2 1))
      true
      (o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H2
       (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
        (K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) k1)
        (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K k1)
        (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
       g e n v1 v2 z v xs))
  true (Nat.ble n 1))=false at htc
 rw [d9,B4,bR] at htc
 cases h0:Nat.ble v.length 1 with
 | true=>rw [h0] at htc;simp at htc
 | false =>
  rw [h0,Bool.cond_false] at htc
  have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
   hmin.1.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
  have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
   Xctx.hdom▸hs.aux w hw
  rw [Xctx.hdom] at htc
  obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
  rw [hxs] at htc
  obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
  have hy:=(hFy _).symm.trans htc
  simp only [d9] at hy
  obtain ⟨h1,h2⟩:=or_false' hy
  rw [← Xctx.hdom] at h1 h2
  refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,h1,fun hph=>?_⟩
  rw [bR,hph,Bool.cond_true] at h2;exact h2
end SoundSearch
def Imp (m L:ℕ):Prop :=
 T&&&m≠0/\T&&&m≠m/\∀ q < L,¬ Sol Z0 m (T&&&m) q (C m (WZ m))
lemma imp_inherit {m m' L:ℕ} (hm':m'&&&m=m') (h0:T&&&m≠0) (h1:T&&&m≠m) (hi:Imp (T := T) m' L):Imp (T := T) m L:=by
 refine ⟨h0,h1,fun q hq hs=>?_⟩
 have hp:=hs.project hm'
 have hT:(T&&&m)&&&m'=T&&&m':=by rw [Nat.and_assoc,Nat.and_comm m m',hm']
 have hW:(fun x=>x&&&m') '' WZ m=WZ m':=by
  ext y;simp only [Set.mem_image,WZ,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,by rw [Nat.and_assoc,Nat.and_comm m m',hm']⟩
  · rintro ⟨w,hw,rfl⟩;exact ⟨w&&&m,⟨w,hw,rfl⟩,by rw [Nat.and_assoc,Nat.and_comm m m',hm']⟩
 rw [hT,hW] at hp
 exact hi.2.2 q hq hp
theorem imp_sym {σ:ℕ->ℕ} {mz mz' L:ℕ} (hσ_lt:∀ i:Fin a8,σ i.val < a8) (hσ_inv:∀ i:Fin a8,σ (σ i.val)=i.val) (hmz:mz < 2 ^ a8) (hmz':mz' < 2 ^ a8) (heqm:a9 σ mz=mz') (heqT:a9 σ (T&&&mz)=T&&&mz') (hraw:∀ w∈rawP,a9 σ w∈rawP) (hi:Imp (T := T) mz L):Imp (T := T) mz' L:=by
 have hlt:∀ i < a8,σ i < a8:=fun i h=>hσ_lt ⟨i,h⟩
 have hinv:∀ i < a8,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩
 have heqm':a9 σ mz'=mz:=by rw [← heqm,o4 hlt hinv hmz]
 have hTmz_lt:T&&&mz < 2 ^ a8:=lt_of_le_of_lt Nat.and_le_right hmz
 have heqT':a9 σ (T&&&mz')=T&&&mz:=by rw [← heqT,o4 hlt hinv hTmz_lt]
 refine ⟨?_,?_,fun q hq hsol=>?_⟩
 · intro h0;apply hi.1
   rw [← heqT',h0,B0 hlt hinv]
 · intro h1;apply hi.2.1
   rw [← heqT',h1,heqm']
 · have hsp:=hsol.perm (m':=mz) hlt hinv
   rw [heqT'] at hsp
   refine hi.2.2 q hq (hsp.mono le_rfl ?_)
   rintro y ⟨x,hx,rfl⟩
   rcases hx with ⟨w,hw,rfl⟩ | (rfl | rfl)
   · rw [r8 hlt hinv,heqm']
     exact Or.inl ⟨a9 σ w,hraw w hw,rfl⟩
   · rw [B0 hlt hinv];exact Or.inr (Or.inl rfl)
   · rw [heqm'];exact Or.inr (Or.inr rfl)
lemma I8 {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (Xctx:Ctx (T := T) mode dom mz tm fm g P) {R:ℕ->ℕ} (hRle:∀ x,R x ≤ MAXR) (hR15:MAXR ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {K z:ℕ} {v:List W} {S G:Finset ℕ} {M:List Shard} (hM_ne:M≠[]) (hM_ph2:∀ k1∈allKeys,(∃ hG:G.Nonempty,k1=G.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true) (hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2->(∃ hG:G.Nonempty,k1=G.min' hG/\∃ hG2:(G.erase k1).Nonempty,k2=(G.erase k1).min' hG2)->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true) (hM_k3:∀ k1∈allKeys,∀ k2∈allKeys,∀ k3∈allKeys,k1 < k2->k2 < k3->(∃ hG:G.Nonempty,k1=G.min' hG/\∃ hG2:(G.erase k1).Nonempty,k2=(G.erase k1).min' hG2)->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\((Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true)\/hb p.h3 k3=true)) (h:∀ p∈M,Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) z v=false) (hs:p4 mode dom mz P tm K z v S) (hcod:∀ w∈v,w.r=R w.tt) (hallR:∀ x∈S,R x≠0) {k':ℕ} (hk:k' ≤ K) (hlG:LiveG R mz tm k' S G) (hmW:∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ)))):False:=by
 have hRle15:∀ x,R x ≤ 15:=fun x=>le_trans (hRle x) hR15
 have hl:Live Z0 mz tm k' S:=hlG.toZ0
 have hmin:Min Z0 mz tm k' S:=⟨hl,fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
 have un:∀ p∈M,∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a) /\
  (y=0\/(y=1/\v.length=K/\NK Z0 mz tm k' S)) /\
  (v.length=K->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) /\
  o6 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 p.h1 (K7 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) (K - 1)) g (K - y) v.length v1 v2 z v xs=false:=by
  intro p hp
  have hp':=h p hp
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ K) n xs fun y v1 v2 =>
     st (Nat.sub K 1) fun k1=>st (Nat.sub K y) fun e =>
      o6 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 p.h1 (K7 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) k1) g e n v1 v2 z v xs)
   true (Nat.ble n 1))=false at hp'
  rw [d9,B4,bR] at hp'
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at hp';simp at hp'
  | false =>
   rw [h0,Bool.cond_false] at hp'
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hl.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at hp'
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at hp'
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy:=(hFy _).symm.trans hp'
   simp only [d9] at hy
   rw [← Xctx.hdom] at hy
   exact ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,hy⟩
 by_cases hGe:G=∅
 · cases hlG.toR hGe with
   | stop =>
    have ⟨p0,hp0⟩:∃ p,p∈M:=by cases M with | nil=>exact absurd rfl hM_ne | cons p _=>exact ⟨p,by simp⟩
    obtain ⟨_,_,_,_,hlen,_,_,_,_,_⟩:=un p0 hp0
    have h1:({tm}:Finset ℕ).card=1:=by simp
    have:=hs.rep.card;omega
   | @bi k0 d a b U _ hal _ =>
    rcases hal with ha0 | hb0
    · exact hallR a (by simp) ha0
    · exact hallR b (by simp) hb0
 · have hG:G.Nonempty:=Finset.nonempty_iff_ne_empty.2 hGe
   obtain ⟨k0,d1,a1,b1,S1,rfl,ha1,hb1,hg1,hbi1,hlG1⟩:=y6 hRle15 hRinj hlG hmW hG
   obtain ⟨K,rfl⟩:∃ j,K=j + 1:=⟨K - 1,by omega⟩
   have hne1:R a1≠R b1:=fun e=>hbi1.1 (hRinj a1 b1 ha1 e)
   have hk1_mem:gkey (R a1) (R b1) d1∈allKeys :=
    n7 (by omega) (hRle a1) (by omega) (hRle b1) hne1
   have hfr1:R (op d1 a1 b1)=0:=by
    by_contra hne
    refine hmW k0 (by omega) (hlG1.toZ0.sol.mono le_rfl fun x hx=>?_)
    have hx':=hbi1.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
   have hmW1:=B5 hbi1 hmW
   have hmin1:Min Z0 mz tm k0 S1:=⟨hlG1.toZ0,fun q hq hs'=>hmW1 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
   have step1:∀ p∈M,hb p.h1 (gkey (R a1) (R b1) d1)=true ->
    ∃ z1 r1,K7 mode dom tm fm g (K + 1) p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1=false /\
     p4 mode dom mz P tm K z1 r1 S1/\∀ w∈r1,w.r=R w.tt:=by
    intro p hp hhb1
    obtain ⟨xs,y,v1,v2,_,hmap,hxok,hyk,hvc,hnode⟩:=un p hp
    have hSe:=NK.sizeB hs.rep.card hmin hk hbi1 hlG1.toZ0 hyk
    have hk1:v.length=K + 1 - y->v.length=K + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩
     · exact ⟨by omega,hvc (by omega) rfl⟩
     · omega
    have hk2:v.length < K + 1 - y->K + 1 - y=K + 1:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
    obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=D0 Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi1 hlG1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
    refine ⟨z1,r1,hf1,hst1,fun w hw=>?_⟩
    rcases hmem1 w hw with ⟨e1,e2⟩ | h'
    · rw [e1,e2,hfr1]
    · exact hcod w h'
   by_cases hG1e:G.erase (G.min' hG)=∅
   · obtain ⟨p,hpM,hhb1,hph2⟩:=hM_ph2 _ hk1_mem ⟨hG,hg1⟩
     obtain ⟨z1,r1,htc2,hst1,hcod1⟩:=step1 p hpM hhb1
     obtain ⟨xs1,y1,v1',v2',hlen1,hmap1,hxok1,hyk1,hvc1,_,hnp1⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
     exact n5 Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) (hlG1.toR hG1e) hmW1 hyk1 hvc1 (hnp1 hph2)
   · have hG1:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 hG1e
     obtain ⟨k1,d2,a2,b2,S2,rfl,ha2,hb2,hg2,hbi2,hlG2⟩:=y6 hRle15 hRinj hlG1 hmW1 hG1
     have hg1_lt_g2:gkey (R a1) (R b1) d1 < gkey (R a2) (R b2) d2:=by
      have hmem:=Finset.min'_mem _ hG1
      rw [Finset.mem_erase] at hmem
      have hle:=Finset.min'_le G _ hmem.2
      omega
     have hne2:R a2≠R b2:=fun e=>hbi2.1 (hRinj a2 b2 ha2 e)
     have hk2_mem:gkey (R a2) (R b2) d2∈allKeys :=
      n7 (by omega) (hRle a2) (by omega) (hRle b2) hne2
     obtain ⟨K',rfl⟩:∃ j,K=j + 1:=⟨K - 1,by omega⟩
     have hfr2:R (op d2 a2 b2)=0:=by
      by_contra hne
      refine hmW1 k1 (by omega) (hlG2.toZ0.sol.mono le_rfl fun x hx=>?_)
      have hx':=hbi2.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
     have hmW2:=B5 hbi2 hmW1
     have hmin2:Min Z0 mz tm k1 S2:=⟨hlG2.toZ0,fun q hq hs'=>hmW2 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
     have hlb2:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1),gkey (R a2) (R b2) d2 + 1 ≤ g:=by
      intro g hg;rw [Finset.mem_erase] at hg;have hle:=Finset.min'_le _ g hg.2;omega
     have hstep2_wit:∃ hG:G.Nonempty,gkey (R a1) (R b1) d1=G.min' hG /\
      ∃ hG2:(G.erase (gkey (R a1) (R b1) d1)).Nonempty,gkey (R a2) (R b2) d2=(G.erase (gkey (R a1) (R b1) d1)).min' hG2 :=
      ⟨hG,hg1,hg1▸hG1,by rw [hg2];congr 1;exact congrArg G.erase hg1.symm⟩
     have step2:∀ p∈M,hb p.h1 (gkey (R a1) (R b1) d1)=true->hb p.h2 (gkey (R a2) (R b2) d2)=true ->
      ∃ z2 r2,
       (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
        (K6 mode dom tm fm g (K' + 2) p.h3 p.ph3 (bif mode then a6 fm else a6 tm) K')
        (A0 mode dom tm fm g (K' + 2) (bif mode then a6 fm else a6 tm) (K' + 2) K')
        (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
        (gkey (R a2) (R b2) d2 + 1) z2 r2=false /\
       p4 mode dom mz P tm K' z2 r2 S2/\∀ w∈r2,w.r=R w.tt:=by
      intro p hpM hhb1 hhb2
      obtain ⟨z1,r1,htc2,hst1,hcod1⟩:=step1 p hpM hhb1
      obtain ⟨xs1,y1,v1',v2',_,hmap1,hxok1,hyk1,hvc1,hnode2,_⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
      have hSe2:=NK.sizeB hst1.rep.card hmin1 (by omega) hbi2 hlG2.toZ0 hyk1
      have hk1':r1.length=K' + 1 - y1->r1.length=K' + 1/\∀ u∈S1,b8 v1' v2' u=false->b6 tm fm S1 u:=fun heq=>by
       rcases hyk1 with rfl | ⟨rfl,hvk,_⟩
       · exact ⟨by omega,hvc1 (by omega) rfl⟩
       · omega
      have hk2':r1.length < K' + 1 - y1->K' + 1 - y1=K' + 1:=fun heq=>by
       rcases hyk1 with rfl | ⟨rfl,hvk,_⟩ <;> omega
      obtain ⟨z2,r2,hf2,hst2,hmem2⟩:=D0 Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 hk1' hk2' hbi2 hlG2.toZ0 hcod1 ha2 hb2 (by omega) hhb2 hnode2
      refine ⟨z2,r2,hf2,hst2,fun w hw=>?_⟩
      rcases hmem2 w hw with ⟨e1,e2⟩ | h'
      · rw [e1,e2,hfr2]
      · exact hcod1 w h'
     set G2:=(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1)
     by_cases hG2e:G2=∅
     · obtain ⟨p,hpM,hhb1,hhb2,hph3⟩:=hM_k2_ph3 _ hk1_mem _ hk2_mem hg1_lt_g2 hstep2_wit
       obtain ⟨z2,r2,hf2,hst2,hcod2⟩:=step2 p hpM hhb1 hhb2
       cases hfast:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
        rw [hfast] at hf2
        exact y4 Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 k1 (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
        rw [hfast] at hf2
        obtain ⟨xs2,y2,v1'',v2'',hlen2,hmap2,hxok2,hyk2,hvc2,_,hnp2⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        exact n5 Xctx hst2 hcod2 hlen2 hmap2 hxok2 (by omega) (by omega) (hlG2.toR hG2e) hmW2 hyk2 hvc2 (hnp2 hph3)
     · have hG2:G2.Nonempty:=Finset.nonempty_iff_ne_empty.2 hG2e
       obtain ⟨k2,d3,a3,b3,S3,rfl,ha3,hb3,hg3,hbi3,hlG3⟩:=y6 hRle15 hRinj hlG2 hmW2 hG2
       have hg2_lt_g3:gkey (R a2) (R b2) d2 < gkey (R a3) (R b3) d3:=by
        have hmem:=Finset.min'_mem _ hG2
        rw [Finset.mem_erase] at hmem
        have hle:=Finset.min'_le _ _ hmem.2
        omega
       have hne3:R a3≠R b3:=fun e=>hbi3.1 (hRinj a3 b3 ha3 e)
       have hk3_mem:gkey (R a3) (R b3) d3∈allKeys :=
        n7 (by omega) (hRle a3) (by omega) (hRle b3) hne3
       obtain ⟨p,hpM,hhb1,hhb2,hp3⟩:=hM_k3 _ hk1_mem _ hk2_mem _ hk3_mem hg1_lt_g2 hg2_lt_g3 hstep2_wit
       obtain ⟨z2,r2,hf2,hst2,hcod2⟩:=step2 p hpM hhb1 hhb2
       cases hfast:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
       | true =>
        rw [hfast] at hf2
        exact y4 Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 (k2 + 1) (by omega) (by omega) (hlG2.toLiveL hlb2) hmW2
       | false =>
        rw [hfast] at hf2
        have hhb3:hb p.h3 (gkey (R a3) (R b3) d3)=true:=by
         rcases hp3 with ⟨e1,e2⟩ | h3
         · rw [e1,e2] at hfast;simp at hfast
         · exact h3
        obtain ⟨xs2,y2,v1'',v2'',_,hmap2,hxok2,hyk2,hvc2,hnode3,_⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        obtain ⟨K'',rfl⟩:∃ j,K'=j + 1:=⟨K' - 1,by omega⟩
        have hSe3:=NK.sizeB hst2.rep.card hmin2 (by omega) hbi3 hlG3.toZ0 hyk2
        have hk1'':r2.length=K'' + 1 - y2->r2.length=K'' + 1/\∀ u∈S2,b8 v1'' v2'' u=false->b6 tm fm S2 u:=fun heq=>by
         rcases hyk2 with rfl | ⟨rfl,hvk,_⟩
         · exact ⟨by omega,hvc2 (by omega) rfl⟩
         · omega
        have hk2'':r2.length < K'' + 1 - y2->K'' + 1 - y2=K'' + 1:=fun heq=>by
         rcases hyk2 with rfl | ⟨rfl,hvk,_⟩ <;> omega
        obtain ⟨z3,r3,hf3,hst3,hmem3⟩:=D0 Xctx hst2 hmin2 (by omega) rfl hmap2 hxok2 hSe3 hk1'' hk2'' hbi3 hlG3.toZ0 hcod2 ha3 hb3 (by omega) hhb3 hnode3
        have hfr3:R (op d3 a3 b3)=0:=by
         by_contra hne
         refine hmW2 k2 (by omega) (hlG3.toZ0.sol.mono le_rfl fun x hx=>?_)
         have hx':=hbi3.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
         rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
        have hcod3:∀ w∈r3,w.r=R w.tt:=fun w hw=>by
         rcases hmem3 w hw with ⟨e1,e2⟩ | h'
         · rw [e1,e2,hfr3]
         · exact hcod2 w h'
        have hlb3:∀ g∈G2.erase (G2.min' hG2),gkey (R a3) (R b3) d3 + 1 ≤ g:=by
         intro g hg;rw [Finset.mem_erase] at hg;have hle:=Finset.min'_le _ g hg.2;omega
        exact y4 Xctx hRle15 hRinj (K'' + 3) K'' (gkey (R a3) (R b3) d3 + 1) z3 r3 S3 hf3 hst3 hcod3 k2 (by omega) (by omega) (hlG3.toLiveL hlb3) (B5 hbi3 hmW2)
theorem imp_of_chk_sym {σ π:ℕ->ℕ} {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hσ_lt:∀ i:Fin a8,σ i.val < a8) (hσ_inv:∀ i:Fin a8,σ (σ i.val)=i.val) (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (heqm:a9 σ mz=mz) (heqT:a9 σ (T&&&mz)=T&&&mz) (hrawP_sym:∀ w∈rawP,a9 σ w∈rawP) (hπ0:π 0=0) (hπ_inv:∀ i:Fin (MAXR + 1),π (π i.val)=i.val) (hπ_le:∀ i:Fin (MAXR + 1),π i.val ≤ MAXR) (hσR_raw:∀ w∈rankP,g9 mz (a9 σ (w&&&mz))=π (g9 mz (w&&&mz))) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp (T := T) e.1 e.2) (hM_ne:M≠[]) (hM:mFullSym π M=true) (hchk:∀ p∈M,chk (T := T) Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp (T := T) mz (K + 1):=by
 classical
 have hlt:∀ i < a8,σ i < a8:=fun i h=>hσ_lt ⟨i,h⟩
 have hinv:∀ i < a8,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩
 have hπ_inv':∀ i ≤ 12,π (π i)=i:=fun i hi=>hπ_inv ⟨i,by unfold MAXR;omega⟩
 have hπ_le':∀ i ≤ 12,π i ≤ 12:=fun i hi=>hπ_le ⟨i,by unfold MAXR;omega⟩
 have ⟨p0,hp0⟩:∃ p,p∈M:=by cases M with | nil=>exact absurd rfl hM_ne | cons p _=>exact ⟨p,by simp⟩
 set tm:=T&&&mz
 set fm:=mz^^^tm
 have hchk0:=hchk p0 hp0
 unfold chk at hchk0;simp only [bR] at hchk0
 have hT0:tm≠0:=by intro e;change T&&&mz=0 at e;rw [nl,e,Nat.beq_refl] at hchk0;simp at hchk0
 have hT1:tm≠mz:=by
  intro e;change T&&&mz=mz at e
  have hb0:Nat.beq (T&&&mz) 0=false:=I6 hT0
  rw [nl,hb0,Bool.cond_false,e,Nat.beq_refl] at hchk0;simp at hchk0
 have hraw:∀ w∈rawP,w&&&mz≠tm:=by
  have hb0:Nat.beq (T&&&mz) 0=false:=I6 hT0
  have hb1:Nat.beq (T&&&mz) mz=false:=I6 hT1
  rw [nl,hb0,hb1,Bool.cond_false,Bool.cond_false] at hchk0
  refine K3 ?_;revert hchk0;cases u7 rawP mz (T&&&mz) <;> simp
 have hσR:∀ x,x&&&mz=x->g9 mz (a9 σ x)=π (g9 mz x):=by
  intro x hx
  by_cases h0:g9 mz x=0
  · rw [h0,hπ0]
    by_contra hne
    obtain ⟨w,hw,he⟩:=(x8 mz (a9 σ x)).1 hne
    have hxlt:x < 2 ^ a8:=lt_of_le_of_lt (by rw [← hx];exact Nat.and_le_right) hmz
    have hx':a9 σ w&&&mz=x:=by
     rw [← heqm,← r8 hlt hinv,he,o4 hlt hinv hxlt]
    exact ((x8 mz x).2 ⟨a9 σ w,hrawP_sym w hw,hx'⟩) h0
  · obtain ⟨w,hw,rfl⟩:=(x8 mz x).1 h0
    exact hσR_raw w ((C6 w).2 hw)
 have hsymKey_inv:∀ k∈allKeys,symKey π (symKey π k)=k:=by
  intro k hk
  unfold allKeys at hk
  rw [List.mem_flatMap] at hk;obtain ⟨i,hi,hk⟩:=hk
  rw [List.mem_flatMap] at hk;obtain ⟨j,hj,hk⟩:=hk
  rw [List.mem_range] at hi hj
  by_cases hij:i < j
  · rw [ite_eq_left hij] at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;>
     rw [x7 (by unfold MAXR at hi;omega) (by unfold MAXR at hj;omega),
      x7 (hπ_le' (i + 1) (by unfold MAXR at hi;omega)) (hπ_le' (j + 1) (by unfold MAXR at hj;omega)),
      hπ_inv' (i + 1) (by unfold MAXR at hi;omega),hπ_inv' (j + 1) (by unfold MAXR at hj;omega)]
  · rw [ite_eq_right hij] at hk;simp at hk
 refine ⟨hT0,hT1,fun q hq hsol=>?_⟩
 obtain ⟨k',hk',S_init,hSsub_init,hl_init⟩:=hsol.live
 have hk'K:k' ≤ K:=by omega
 have hex0:∃ r,Sol Z0 mz tm r (C mz (WZ mz)):=⟨k',hl_init.sol.mono le_rfl hSsub_init⟩
 obtain ⟨k0,hk0_le,hk0_sol,hk0_min⟩:∃ k0 ≤ K,Sol Z0 mz tm k0 (C mz (WZ mz))/\∀ r < k0,¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
  ⟨Nat.find hex0,le_trans (Nat.find_min' hex0 (hl_init.sol.mono le_rfl hSsub_init)) hk'K,Nat.find_spec hex0,fun r hr=>Nat.find_min hex0 hr⟩
 have hExSG:∃ sc,∃ (S0 G0:Finset ℕ),(S0:Set ℕ) ⊆ WZ mz/\LiveG (g9 mz) mz tm k0 S0 G0/\y5 G0=sc:=by
  obtain ⟨k1,hk1,S1,hS1sub,hl1⟩:=hk0_sol.live
  have hk1_eq:k0=k1:=by by_contra hne;exact hk0_min k1 (by omega) (hl1.sol.mono le_rfl hS1sub)
  subst hk1_eq
  have hS1_min:∀ r < k0,¬ Sol Z0 mz tm r (C mz S1):=fun r hr hs' =>
   hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx);exact hS1sub hx;exact Or.inr hx))
  have hS1_sub_mz:∀ x∈S1,x&&&mz=x:=fun x hx=>by
   rcases hS1sub hx with ⟨w,_,rfl⟩ | (rfl | rfl)
   · rw [Nat.and_assoc,Nat.and_self]
   · simp
   · rw [Nat.and_self]
  have hT_mz:tm&&&mz=tm:=by change (T&&&mz)&&&mz=T&&&mz;rw [Nat.and_assoc,Nat.and_self]
  have hprop:=Min.proper hT_mz hT0 hT1 hS1_sub_mz ⟨hl1,hS1_min⟩
  have hS1_WZ:(S1:Set ℕ) ⊆ WZ mz:=fun x hx=>by
   rcases hS1sub hx with hw | (rfl | rfl)
   · exact hw
   · exact absurd hx hprop.1
   · exact absurd hx hprop.2
  obtain ⟨G1,hG1⟩:=hl1.toG (R:=g9 mz)
  exact ⟨y5 G1,S1,G1,hS1_WZ,hG1,rfl⟩
 obtain ⟨S0,G0,hS0_WZ,hlG0,hsc_eq⟩:=Nat.find_spec hExSG
 have hsc_min:∀ (S1 G1:Finset ℕ),(S1:Set ℕ) ⊆ WZ mz->LiveG (g9 mz) mz tm k0 S1 G1->y5 G0 ≤ y5 G1:=fun S1 G1 h1 h2=>by
  rw [hsc_eq];exact Nat.find_min' hExSG ⟨S1,G1,h1,h2,rfl⟩
 have hS0_sub_mz:∀ x∈S0,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,_,rfl⟩:=hS0_WZ hx;rw [Nat.and_assoc,Nat.and_self]
 have hS0_img_WZ:((S0.image (a9 σ):Finset ℕ):Set ℕ) ⊆ WZ mz:=by
  intro y hy;rw [Finset.mem_coe,Finset.mem_image] at hy
  obtain ⟨x,hxS,rfl⟩:=hy
  obtain ⟨w,hw,rfl⟩:=hS0_WZ hxS
  rw [r8 hlt hinv,heqm];exact ⟨a9 σ w,hrawP_sym w hw,rfl⟩
 have hlG0_sym:LiveG (g9 mz) mz tm k0 (S0.image (a9 σ)) (G0.image (symKey π)) :=
  hlG0.perm hlt hinv hmz heqT (E7 mz) hπ0 hπ_inv' hσR hS0_sub_mz
 have hsc_sym:y5 G0 ≤ y5 (G0.image (symKey π)):=hsc_min _ _ hS0_img_WZ hlG0_sym
 have hG0_lt:∀ g∈G0,g < 512:=hlG0.mem_lt (fun x=>le_trans (E7 mz x) (by decide))
 have hG0s_lt:∀ g∈G0.image (symKey π),g < 512:=hlG0_sym.mem_lt (fun x=>le_trans (E7 mz x) (by decide))
 have hmin1_sym:∀ (hG:G0.Nonempty),G0.min' hG ≤ symKey π (G0.min' hG):=by
  intro hG
  set g1:=G0.min' hG
  have hGs:(G0.image (symKey π)).Nonempty:=hG.image _
  set gs1:=(G0.image (symKey π)).min' hGs
  have hle_gs1:gs1 ≤ symKey π g1:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
  have hg1_lt:g1 < 512:=hG0_lt g1 (Finset.min'_mem _ hG)
  have hgs1_lt:gs1 < 512:=hG0s_lt gs1 (Finset.min'_mem _ hGs)
  unfold y5 at hsc_sym
  rw [dite_eq_left hG,dite_eq_left hGs] at hsc_sym
  dsimp only at hsc_sym
  change g1 * 1024 + (if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
   gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  have h2_le:(if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
   · omega
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
   · omega
  have:g1 ≤ gs1:=by omega
  omega
 have hmin2_sym:∀ (hG:G0.Nonempty) (hG2:(G0.erase (G0.min' hG)).Nonempty),
  symKey π (G0.min' hG)=G0.min' hG->(G0.erase (G0.min' hG)).min' hG2∈allKeys ->
  (G0.erase (G0.min' hG)).min' hG2 ≤ symKey π ((G0.erase (G0.min' hG)).min' hG2):=by
  intro hG hG2 hfp hg2_all
  set g1:=G0.min' hG
  set g2:=(G0.erase g1).min' hG2
  have hGs:(G0.image (symKey π)).Nonempty:=hG.image _
  set gs1:=(G0.image (symKey π)).min' hGs
  have hgs1_le:gs1 ≤ g1:=by rw [← hfp];exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
  have h2_lt:g2 < 512:=hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hG2))
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
   · omega
  unfold y5 at hsc_sym
  rw [dite_eq_left hG,dite_eq_left hGs] at hsc_sym
  dsimp only at hsc_sym
  change g1 * 1024 + (if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
   gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  rw [dite_eq_left hG2] at hsc_sym
  change g1 * 1024 + g2 ≤ gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  have hgs1_eq:gs1=g1:=by omega
  have hg2_mem:g2∈G0/\g2≠g1:=by
   have hm:=Finset.min'_mem _ hG2;rw [Finset.mem_erase] at hm;exact ⟨hm.2,hm.1⟩
  have hsg2_ne:symKey π g2≠gs1:=by
   rw [hgs1_eq];intro eq
   have:=congrArg (symKey π) eq
   rw [hsymKey_inv g2 hg2_all,hfp] at this
   exact hg2_mem.2 this
  have hsg2_mem:symKey π g2∈(G0.image (symKey π)).erase gs1 :=
   Finset.mem_erase.2 ⟨hsg2_ne,Finset.mem_image_of_mem _ hg2_mem.1⟩
  have hGs2:((G0.image (symKey π)).erase gs1).Nonempty:=⟨symKey π g2,hsg2_mem⟩
  rw [dite_eq_left hGs2] at hsc_sym
  have hle_gs2:=Finset.min'_le _ _ hsg2_mem
  omega
 simp only [mFullSym,d9,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true] at hM
 have hM_ph2:∀ k1∈allKeys,(∃ hG:G0.Nonempty,k1=G0.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true:=by
  rintro k1 hk1 ⟨hG,rfl⟩
  have hle:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,_⟩,h2⟩,_⟩,_⟩) | ⟨⟨p,hpM,h1,h2⟩,_⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,h2⟩
  · exact ⟨p,hpM,h1,h2⟩
 have hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true:=by
  rintro k1 hk1 k2 hk2 hlt12 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,_⟩,h4⟩) | ⟨_,h2⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,h4⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨⟨p,hpM,⟨h1,h2'⟩,h4⟩,_⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
      have hle2:=hmin2_sym hG hG2 hfp hk2
      omega
    · obtain ⟨p,hpM,h1,h2',_,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',h4⟩
    · exact ⟨p,hpM,h1,h2',h4⟩
 have hM_k3:∀ k1∈allKeys,∀ k2∈allKeys,∀ k3∈allKeys,k1 < k2->k2 < k3 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\((Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true)\/hb p.h3 k3=true):=by
  rintro k1 hk1 k2 hk2 k3 hk3 hlt12 hlt23 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩) | ⟨_,h2⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,Or.inl ⟨h3,h4⟩⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨_,h3⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
      have hle2:=hmin2_sym hG hG2 hfp hk2
      omega
    · obtain ⟨p,hpM,h1,h2',h3,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',Or.inl ⟨h3,h4⟩⟩
    · rcases h3 _ hk3 with hble3 | hu3
      · have:=Nat.le_of_ble_eq_true hble3;omega
      · obtain ⟨p,hpM,h1,h2',h3'⟩:=X0 hu3
        exact ⟨p,hpM,h1,h2',Or.inr h3'⟩
 have hl0:Live Z0 mz tm k0 S0:=hlG0.toZ0
 have hS0_min:∀ r < k0,¬ Sol Z0 mz tm r (C mz S0):=fun r hr hs' =>
  hk0_min r hr (hs'.mono le_rfl (z6 hS0_WZ))
 have hT_mz:tm&&&mz=tm:=by change (T&&&mz)&&&mz=T&&&mz;rw [Nat.and_assoc,Nat.and_self]
 have hprop:=Min.proper hT_mz hT0 hT1 hS0_sub_mz ⟨hl0,hS0_min⟩
 have hS0_card2:2 ≤ S0.card:=by
  by_contra hc
  have hpos:0 < S0.card:=by cases hl0 <;> simp
  have hcard1:S0.card=1:=by omega
  obtain ⟨x,hx_eq⟩:=Finset.card_eq_one.1 hcard1
  have hsol0:Sol Z0 mz tm 0 (C mz (WZ mz)):=by
   cases hl0 with
   | stop=>exact .done (k8 _ _ (hS0_WZ (by simp)))
   | @bi k2 d a b U hab _ _ =>
    have ha:a∈({x}:Finset ℕ):=by rw [← hx_eq];simp
    have hb:b∈({x}:Finset ℕ):=by rw [← hx_eq];simp
    simp at ha hb;exact absurd (ha.trans hb.symm) hab
  have hk0_zero:k0=0:=by by_contra hne;exact hk0_min 0 (by omega) hsol0
  subst hk0_zero
  cases hl0 with
  | stop=>obtain ⟨w,hw,he⟩:=hS0_WZ (by simp:tm∈({tm}:Finset ℕ));exact hraw w hw he
 set mode:=false
 set dom:=bif mode then tm else fm
 set P:=Q.map Prod.fst
 set g:=pL (Q.map fun _=>8)
 set v:=Q5 mode dom P mz rawP
 have hXctx:Ctx (T := T) mode dom mz tm fm g P:=by
  refine ⟨rfl,hmz,rfl,rfl,rfl,hT0,hT1,?_,?_⟩
  · intro j hj;rw [List.length_map] at hj
    have hget:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
    rw [hget];have hmem:Q[j]∈Q:=List.getElem_mem hj
    have hsub:=(hQsub _ hmem).1;have himp:=hQimp _ hmem
    have hTeq:tm&&&(Q[j]).1=T&&&(Q[j]).1:=by change (T&&&mz)&&&(Q[j]).1=_;rw [Nat.and_assoc,Nat.and_comm mz,hsub]
    rw [hTeq];exact ⟨hsub,himp.1,himp.2.1⟩
  · change pL (Q.map fun _=>8)=_
    rw [W1,List.length_map,List.length_map]
    refine p7 fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 obtain ⟨hv_srt,hv_mem,hv_cov⟩:=X7 mode dom P mz rawP
 have hv_nd:(v.map W.tt).Nodup:=by
  change (v.map W.tt).Pairwise (·≠·);rw [List.pairwise_map];exact hv_srt.imp fun h=>ne_of_gt h
 let r:=v.filter (fun w=>decide (w.tt∈S0))
 have hr_sub:r.Sublist v:=List.filter_sublist
 have hr_rep:Rep r S0:=by
  refine ⟨hv_nd.sublist (hr_sub.map _),Finset.ext fun x=>?_⟩
  simp only [r,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS
  · intro hx;obtain ⟨w0,hw0,rfl⟩:=hS0_WZ hx
    have h0:w0&&&mz≠0:=fun e=>hprop.1 (e▸hx)
    have h1:w0&&&mz≠mz:=fun e=>hprop.2 (e▸hx)
    obtain ⟨w,hwv,htt⟩:=hv_cov w0 hw0 h0 h1
    exact ⟨w,⟨hwv,htt.symm▸hx⟩,htt⟩
 let b:ℕ->ℕ:=fun j=>K - (Q.getD j (0,0)).2
 have hb31:∀ j < P.length,b j ≤ 7:=fun j hj=>by
  rw [List.length_map] at hj
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  simp only [b,hgetQ];exact (hQsub _ (List.getElem_mem hj)).2
 have hcl:Cl P tm K b S0:=by
  intro j hj q hq hsol'
  rw [List.length_map] at hj
  have hgetP:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  rw [hgetP] at hsol';simp only [b,hgetQ] at hq
  have hmem:Q[j]∈Q:=List.getElem_mem hj
  have hsub:=(hQsub _ hmem).1;have himp:=hQimp _ hmem
  have hTeq:tm&&&(Q[j]).1=T&&&(Q[j]).1:=by change (T&&&mz)&&&(Q[j]).1=_;rw [Nat.and_assoc,Nat.and_comm mz,hsub]
  have hIm_sub:Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1:=by
   rintro y ⟨x,hx,rfl⟩;obtain ⟨w,hw,rfl⟩:=hS0_WZ hx
   exact ⟨w,hw,by dsimp only;rw [Nat.and_assoc,Nat.and_comm mz,hsub]⟩
  rw [hTeq] at hsol';exact himp.2.2 q (by omega) (hsol'.mono le_rfl (z6 hIm_sub))
 have hv_wok:∀ w∈v,WOk P w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=hv_mem w hw;exact zb1 mode dom P mz (x&&&mz)
 have hr_cnt:∀ j < P.length,cnt r j ≤ b j :=
  K0 hXctx hr_rep (fun w hw=>hv_wok w (hr_sub.subset hw)) hcl ⟨hl0,hS0_min⟩ hk0_le
 have hr_len:r.length=S0.card:=hr_rep.card.symm
 have hr_st:p4 mode dom mz P tm K (pk P.length (fun j=>8 + b j - cnt r j)) r S0:=by
  refine ⟨hr_rep,fun w hw=>?_,fun w hw=>?_,fun w hw=>hv_wok w (hr_sub.subset hw),b,hb31,hcl,rfl⟩
  · obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);change (x&&&mz)&&&mz=x&&&mz;rw [Nat.and_assoc,Nat.and_self]
  · obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);rfl
 have hr_cod:∀ w∈r,w.r=g9 mz w.tt:=fun w hw=>by obtain ⟨x,_,rfl⟩:=hv_mem w (hr_sub.subset hw);rfl
 have hallR:∀ x∈S0,g9 mz x≠0:=fun x hx=>(x8 mz x).2 (hS0_WZ hx)
 have hmW:∀ r' < k0,¬ Sol Z0 mz tm r' (C mz ({x | g9 mz x≠0} ∪ (S0:Set ℕ))):=by
  intro r' hr' hs';refine hk0_min r' hr' (hs'.mono le_rfl (z6 ?_))
  rintro x (hx | hx);exact (x8 mz x).1 hx;exact hS0_WZ hx
 have hB_eq:pL (Q.map fun e=>8 + (K - e.2))=pk P.length (fun j=>8 + b j - cnt [] j):=by
  rw [W1,List.length_map,List.length_map];refine p7 fun j hj=>?_
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
  simp only [b,cnt,List.map_nil,List.sum_nil,Nat.sub_zero]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
 have hS0_sub_V:S0 ⊆ (v.map W.tt).toFinset:=fun x hx=>by
  obtain ⟨w,hwr,rfl⟩:=hr_rep.mem.1 hx
  exact List.mem_toFinset.2 (List.mem_map_of_mem (hr_sub.subset hwr))
 have hv_covTF:∀ t f,TF tm fm t f->∃ w∈(v.map W.tt).toFinset,l9 w t f:=fun t f htf=>by
  obtain ⟨u,huS,hsep⟩:=hl0.cov htf.1 (b7 hXctx.htm (hXctx.hfm▸htf.2))
  exact ⟨u,hS0_sub_V huS,hsep⟩
 have hv_aux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw=>by
  obtain ⟨x,_,rfl⟩:=hv_mem w hw;rfl
 have hv_repV:Rep v (v.map W.tt).toFinset:=⟨hv_nd,rfl⟩
 have htop:∀ p∈M,Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) (pk P.length (fun j=>8 + b j - cnt r j)) r=false:=by
  intro p hp;have hc:=hchk p hp;unfold chk at hc
  have hb0:Nat.beq tm 0=false:=I6 hT0
  have hb1:Nat.beq tm mz=false:=I6 hT1
  have hhit:u7 rawP mz tm=false:=by
   cases h':u7 rawP mz tm
   · rfl
   · exfalso;obtain ⟨w,hw,he⟩:=N1 h';exact hraw w hw he
  change @Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (za0 v fun v=>za2 (bif mode then a6 fm else a6 tm) fun bits =>
      st dom fun dom=>st tm fun tm=>st fm fun fm=>st g fun g=>st (pL (Q.map fun e=>8 + (K - e.2))) fun B =>
       i7 mode dom bits v fun xs =>
        g6 g K xs 0 B (fun z acc=>Y4 mode dom tm fm g K p.h1 p.h2 p.ph2 p.h3 p.ph3 bits z acc))
     true (u7 rawP mz tm))
    true (Nat.beq tm mz))
   true (Nat.beq tm 0)=false at hc
  rw [bR,bR,bR,hb0,hb1,hhit,Bool.cond_false,Bool.cond_false,Bool.cond_false,
   Z9,za1,d9,d9,d9,d9,d9,hB_eq] at hc
  obtain ⟨xsV,hxsV,hmapV,hxokV⟩:=j0 hXctx.hmz hXctx.htm hXctx.hfm mode hXctx.hmode hv_repV hv_aux hv_covTF _
  rw [hxsV] at hc
  have hxsV_nd:(xsV.map (fun e=>e.w.tt)).Nodup:=by
   have:xsV.map (fun e=>e.w.tt)=v.map W.tt:=by rw [← hmapV,List.map_map];rfl
   rw [this];exact hv_nd
  have hessV:∀ e∈xsV,e.x≠0->e.w∈r:=fun e he hex=>by
   have hex_bit:∃ t,e.x.testBit t=true:=by
    by_contra hall;push Not at hall
    exact hex (Nat.eq_of_testBit_eq fun t=>by rw [Nat.zero_testBit];cases h:e.x.testBit t;rfl;exact absurd h (hall t))
   obtain ⟨t,ht⟩:=hex_bit
   obtain ⟨i,htf,huq⟩:=((hxokV e he).1 t).1 ht
   obtain ⟨u,huS,hsep⟩:=hl0.cov htf.1 (b7 hXctx.htm (hXctx.hfm▸htf.2))
   have hue:u=e.w.tt:=by by_contra hne;exact huq.2 u (hS0_sub_V huS) hne hsep
   obtain ⟨w,hwr,hwt⟩:=hr_rep.mem.1 (hue▸huS)
   have hev:e.w∈v:=hmapV▸List.mem_map_of_mem he
   have hwv:w∈v:=hr_sub.subset hwr
   have hwe:w=e.w:=k9 hv_nd w hwv e.w hev hwt
   exact hwe▸hwr
  have hsz:=Min.size ⟨hl0,hS0_min⟩
  have hres:=E4 hXctx.hg xsV 0 b [] _ (fun e he=>hv_wok e.w (hmapV▸List.mem_map_of_mem he)) hb31 hc r
   (hmapV.symm▸hr_sub) hessV hxsV_nd (by omega) (by omega) (fun j hj=>by simpa [cnt] using hr_cnt j hj)
  simpa [cnt] using hres
 exact I8 hXctx (E7 mz) (by decide) (V8 mz) hM_ne hM_ph2 hM_k2_ph3 hM_k3 htop hr_st hr_cod hallR hk0_le hlG0 hmW
theorem imp_of_chk {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp (T := T) e.1 e.2) (hM:mFull M=true) (hchk:∀ p∈M,chk (T := T) Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp (T := T) mz (K + 1):=by
 have hMne:M≠[]:=by rintro rfl;exact absurd hM (by decide)
 exact imp_of_chk_sym (σ:=id) (π:=id) (fun i=>i.isLt) (fun _=>rfl) hmz hK31
  (v7 hmz) (v7 (lt_of_le_of_lt Nat.and_le_right hmz))
  (fun w hw=>by rw [v7 (Z4 w hw)];exact hw)
  rfl (fun _=>rfl) (fun i=>Nat.le_of_lt_succ i.isLt)
  (fun w _=>by rw [v7 (lt_of_le_of_lt Nat.and_le_right hmz)];rfl)
  hQsub hQimp hMne hM hchk
end Soundness
section Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma za3 (gs:List Gate) (out:ℕ) (hg:∀ g∈gs,Q1 g) (hTsub:T&&&FULL=T) (w:List ℕ) (S:Set ℕ) (h0:0∈S) (hF:FULL∈S) (hw:∀ u∈w,u∈S/\u&&&FULL=u) (he:∀ k < a8,(gs.foldl step (w.map (X5 k))).getD out false=T.testBit k):Sol Z0 FULL T gs.length S:=by
 induction gs generalizing w S with
 | nil =>
  have hv:w.getD out 0=T:=by
   have hout_sub:w.getD out 0&&&FULL=w.getD out 0:=by
    by_cases h:out < w.length
    · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).2
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];simp
   apply Nat.eq_of_testBit_eq;intro k
   by_cases hk:k < a8
   · simpa only [List.foldl_nil,K9,X5] using he k hk
   · have h1:(w.getD out 0).testBit k=false:=by
      rw [← hout_sub,Nat.testBit_and,B7 k (by omega),Bool.and_false]
     have h2:T.testBit k=false:=by
      rw [← hTsub,Nat.testBit_and,B7 k (by omega),Bool.and_false]
     rw [h1,h2]
  refine .done ?_
  rw [← hv]
  by_cases h:out < w.length
  · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).1
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];exact h0
 | cons g gs ih =>
  let z:=A4 w g
  have hgl:=hg g (by simp)
  have hget:∀ i,w.getD i 0∈S/\w.getD i 0&&&FULL=w.getD i 0:=fun i=>by
   by_cases h:i < w.length
   · exact hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])
   · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];exact ⟨h0,by simp⟩
  have hz_sub:z&&&FULL=z:=P4 w g hgl (fun u hu=>(hw u hu).2)
  have hnext:∀ k < a8,(gs.foldl step ((w++[z]).map (X5 k))).getD out false=T.testBit k:=fun k hk=>by
   simpa only [List.foldl_cons,N2 w g hgl k hk] using he k hk
  have cont:∀ {S':Set ℕ},S ⊆ S'->z∈S'->Sol Z0 FULL T gs.length S':=fun {S'} hsub hz' =>
   ih (fun t ht=>hg t (by simp [ht])) (w++[z]) S' (hsub h0) (hsub hF) (fun u hu=>by
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨hsub (hw u hu).1,(hw u hu).2⟩
    · rw [List.mem_singleton.1 hu];exact ⟨hz',hz_sub⟩) hnext
  obtain ⟨opg,args⟩:=g;obtain ⟨hop,cap⟩:=hgl
  change opg=.and\/opg=.or at hop;change args.length ≤ 2 at cap
  rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
  · rcases hop with rfl | rfl
    · exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl
    · exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl
  · rcases hop with rfl | rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0&&&FULL=w.getD i 0;exact (hget i).2
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (Nat.le_succ _) subset_rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0|||0=w.getD i 0;simp
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (Nat.le_succ _) subset_rfl
  · rcases hop with rfl | rfl
    · have hz_eq:z=op false (w.getD i 0) (w.getD j 0):=by
       change w.getD i 0&&&(w.getD j 0&&&FULL)=w.getD i 0&&&w.getD j 0;rw [(hget j).2]
      exact .bi (d:=false) (hget i).1 (hget j).1 (E5 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq];simp))
    · have hz_eq:z=op true (w.getD i 0) (w.getD j 0):=by
       simp [z,A4,op]
      exact .bi (d:=true) (hget i).1 (hget j).1 (E5 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq];simp))
theorem no_rep (za7 : T &&& FULL = T) (s:ℕ) (hi:Imp (T := T) FULL (s + 1)):¬ (∃ C:Circuit,Monotone2 C/\C.size ≤ s/\PEqualNP.Represents.Represents (fun (u:Fin NR) (v:Fin NC)=>T.testBit (NC * u.val + v.val)) C):=by
 rintro ⟨Cir,hmono,hsize,hrep⟩
 have hg:∀ g∈Cir.gates,Q1 g:=fun g hgm=>by
  obtain ⟨hop,hlen⟩:=hmono g hgm;exact ⟨by simpa using hop,hlen⟩
 have he:∀ k < a8,(Cir.gates.foldl step (rawP.map (X5 k))).getD Cir.output false=T.testBit k:=by
  intro k hk
  have hu:k / NC < NR:=by unfold NR NC a8 at *;omega
  have hv:k % NC < NC:=Nat.mod_lt k (by decide)
  have hidx:NC * (k / NC) + k % NC=k:=by unfold NC at *;omega
  have h:=hrep ⟨k / NC,hu⟩ ⟨k % NC,hv⟩
  rw [← H8 ⟨k / NC,hu⟩ ⟨k % NC,hv⟩] at h
  dsimp only at h
  rw [hidx] at h
  exact h
 have hw:∀ u∈rawP,u∈C FULL (WZ FULL)/\u&&&FULL=u:=fun u hu =>
  ⟨Or.inl ⟨u,hu,L0 u hu⟩,L0 u hu⟩
 have hsol:=za3 Cir.gates Cir.output hg za7 rawP (C FULL (WZ FULL)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw he
 have himp:=hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize;omega)
 rw [za7] at himp
 exact himp hsol
end Bridge

end Table
/-- A successful complete check, with a proved price for each restriction, excludes
all circuits in the specified budget. The mask chooses the entries to be tested. -/
theorem exclusion_of_replay (bits mask budget : ℕ) (prices : List (ℕ × ℕ))
    (domain : mask < 2^36) (small : budget ≤ 31)
    (nested : ∀ p ∈ prices, p.1 &&& mask = p.1 ∧ budget - p.2 ≤ 7)
    (known : ∀ p ∈ prices, Imp (T := bits) p.1 p.2)
    (checked : chk (T := bits) prices mask budget FF FF 1 FF 1 = false) :
    Imp (T := bits) mask (budget+1) := by
  apply imp_of_chk (M := n3) domain small nested known m1
  intro e he
  simp only [n3, List.mem_cons, List.not_mem_nil, or_false] at he
  subst e
  exact checked

/-- Apply a full-table exclusion certificate to any monotone fan-in-two circuit
on the twelve one-hot input wires. Row and column numbers start at zero. -/
theorem circuit_lower_bound (bits budget : ℕ) (fits : bits &&& FULL = bits)
    (certificate : Imp (T := bits) FULL (budget+1)) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (rep : PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit bits (6*i.val+j.val)) C) :
    budget+1 ≤ C.size := by
  by_contra! small
  exact no_rep fits budget certificate ⟨C,mono,by omega,rep⟩

#print axioms exclusion_of_replay
#print axioms circuit_lower_bound

end PEqualNP.SixBySixCircuitSearch
