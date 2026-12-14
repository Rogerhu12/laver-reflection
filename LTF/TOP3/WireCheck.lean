import LTF.TOP3.WireCost

/-! Run PA induction on segments of this particular proof. The indexed
predicate C n q is the exclusion of a bad reading of q at cost n.
Only singleton origins occurring on the wire are requested. -/

namespace LTF.TOP3.Wire
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M]
variable {d t q p i j a u v x o b : M} {C : M → M → Prop}

structure Rules (d : M) (C : M → M → Prop) : Prop where
  expressed : Definable₂ C
  weaken : ∀ {n m c}, C n c → le n m → C m c
  mp : ∀ {n m a c}, lt (impCode a c) d → C n (impCode a c) → C m a → C (bill n m) c
  gen : ∀ {n a}, C n a → ∀ x, lt (allCode x a) d → C (S n) (allCode x a)

def Occurs (d q o : M) :=
  ∃ i v, Drops d i (row q (one 0 o) v)

def Each (d : M) (C : M → M → Prop) :=
  ∀ q o, Occurs d q o → Checked (row q (one 0 o) (num 0)) q →
    C (row q (one 0 o) (num 0)) q

private def Earlier (d : M) (C : M → M → Prop) (n : M) :=
  ∀ t, lt t n → Segment d t → ∀ q, Checked t q → C t q

omit [IsPA M] in
private theorem earlierDef {S : M → Prop} {K : M → M → Prop}
    (s : Definable S) (k : Definable₂ K) (v : Definable₂ C) :
    Definable (fun n => ∀ t, lt t n → S t → ∀ q, K t q → C t q) := by
  unfold Definable
  apply dp_all
  apply dp_imp
  · exact dp_lt (dt_var 0) (dt_var 1)
  apply dp_imp
  · exact app₁ s (dt_var 0)
  apply dp_all
  exact dp_imp (app₂ k (dt_var 1) (dt_var 0)) (app₂ v (dt_var 1) (dt_var 0))

private theorem stepDef (d : M) (r : Rules d C) : Definable (Earlier d C) :=
  earlierDef (segmentDef d) (checkedDef (M := M)) r.expressed

private theorem origin (r : Rules d C) (leaf : Each d C)
    (hit : Segment d (row u (one 0 o) p)) (ok : Checked (row u (one 0 o) p) q) :
    C (row u (one 0 o) p) q := by
  obtain ⟨eq,h⟩ := Leaf.shorten ok rfl
  subst u
  obtain ⟨_,_,v,_,_,onTape,_⟩ := hit.wire (drops_start _)
  exact r.weaken (leaf q o ⟨_,v,onTape⟩ h) (singleLe ..)

private theorem majorUse (r : Rules d C) (prev : Earlier d C t)
    (place : Place t t p i u) (hit : Segment d t)
    (side : LeftCase (fun _ => True) t u b) :
    lt b d ∧ C (bill p p) b := by
  have su := hit.drop place.2.2.choose_spec
  have up : le u p := lt_succ.mp place.1.2.1
  rcases side with h | ⟨f,g,s,k,c,eq,drop,mdata,hf,hg⟩
  · exact ⟨lt_of_lt_of_le (checkedLow h.2.1) (segmentLe su),
      r.weaken (prev u h.1 su b h.2.1) (le_trans up (billOne _))⟩
  have sj : Segment d (joinTape g s f) := by
    rw [eq] at su
    exact su.drop (drops_next _ (drops_start _))
  have lp : le (joinTape g s f) p := by
    rw [eq] at up
    exact le_trans (le_of_lt (snd_lt_pair ..)) up
  have sf := sj.drop drop
  have sg := sj.cut (c := g) ⟨s,f,metaSpan mdata,rfl⟩
  have bound := lt_of_lt_of_le (checkedLow hf.2.1) (segmentLe sf)
  have l : lt b (impCode c b) :=
    lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)
  refine ⟨lt_trans l bound,?_⟩
  exact r.mp bound (r.weaken (prev f hf.1 sf _ hf.2.1) (le_trans (lt_succ.mp drop.2.1) lp))
    (r.weaken (prev g hg.1 sg _ hg.2.1) (le_trans (le_add_right ..) lp))

private theorem minorUse (r : Rules d C) (prev : Earlier d C t)
    (place : Place t t p j v) (hit : Segment d t)
    (side : RightCase (fun _ => True) t u v a) :
    C p a := by
  have sv := hit.drop place.2.2.choose_spec
  have vp : le v p := lt_succ.mp place.1.2.1
  rcases side with h | ⟨c,s,y,b,eq,_,⟨k,cert⟩,h⟩
  · exact r.weaken (prev v h.1 sv a h.2.1) vp
  have sc := sv.cut (c := c) ⟨s,u,certSpan cert,eq⟩
  rw [eq] at vp
  exact r.weaken (prev c h.1 sc a h.2.1) (le_trans (le_add_right ..) vp)

private theorem checkStep (r : Rules d C) (leaf : Each d C) (prev : Earlier d C t)
    (hit : Segment d t) (ok : Checked t q) : C t q := by
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases h with
  | logic _ _ _ _ _ => exact origin r leaf hit ok
  | zf _ _ _ => exact origin r leaf hit ok
  | scheme _ _ _ => exact origin r leaf hit ok
  | mp z p i j a =>
    obtain ⟨_,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ ok rfl
    have big := majorUse r prev pu hit lhs
    exact r.weaken (r.mp big.1 big.2 (minorUse r prev pv hit rhs))
      (threePieces ..)
  | gen z p i x a =>
    obtain ⟨_,eq,u,du,cu⟩ := generalization ok rfl
    have g := hit.drop (drops_next _ du)
    have less : lt u (row z (three 2 i x a) p) :=
      lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
    have bound := lt_of_lt_of_le (checkedLow ok) (segmentLe hit)
    rw [eq] at bound ⊢
    exact r.weaken (r.gen (prev u less g a cu) x bound) (succ_le_of_lt less)

theorem check (r : Rules d C) (leaf : Each d C)
    (hit : Segment d t) (ok : Checked t q) : C t q := by
  have run : Earlier d C (S t) := by
    apply induction_on (S t) (stepDef d r)
    · exact fun _ h => (not_lt_zero _ h).elim
    intro n ih v hv
    rcases lt_succ.mp hv with h|rfl
    · exact ih v h
    exact fun g _ c => checkStep r leaf ih g c
  exact run t (lt_succ_self t) hit q ok

theorem conclude (r : Rules d C) (leaf : Each d C) (ok : Checked d q) : C d q :=
  check r leaf (Segment.suffix (drops_start _)) ok

#print axioms check
#print axioms conclude
end LTF.TOP3.Wire
