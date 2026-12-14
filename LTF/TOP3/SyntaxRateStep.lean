import LTF.TOP3.SyntaxRules

/-! The two applications in a mixed MP are kept distinct. The split
uses checked subsegments of the original tape, including the specialized
certificate in the right premise. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open Wire (checkedLow segmentLe Occurs)
variable {M : Type} [Ops M] [IsPA M]
  {d t q p i j a u v x o b n k m : M} {C : M → M → Prop}

def Origins (d : M) (C : M → M → Prop) (o : M) :=
  ∀ q r, Occurs d q r → Checked (row q (one 0 r) (num 0)) q → C o q

def Previous (d : M) (C : M → M → Prop) (t n : M) :=
  ∀ u, lt u t → Segment d u → ∀ a, Checked u a → C n a

namespace Rates

private theorem fromOrigin {r : M} (f : Origins d C o)
    (hit : Segment d (row u (one 0 r) p)) (ok : Checked (row u (one 0 r) p) q) :
    C o q := by
  obtain ⟨eq,h⟩ := Leaf.shorten ok rfl
  subst u
  obtain ⟨_,_,v,_,_,onTape,_⟩ := hit.wire (drops_start _)
  exact f q r ⟨_,v,onTape⟩ h

private theorem major (r : Rates d C k) (prev : Previous d C t n)
    (place : LTF.I.References.Place t t p i u) (hit : Segment d t)
    (side : LeftCase (fun _ => True) t u b) :
    lt b d ∧ C (add n k) b := by
  have su := hit.drop place.2.2.choose_spec
  rcases side with h | ⟨f,g,s,w,c,eq,drop,mdata,hf,hg⟩
  · exact ⟨lt_of_lt_of_le (checkedLow h.2.1) (segmentLe su),
      r.weaken (prev u h.1 su b h.2.1) (le_add_right ..)⟩
  have sj : Segment d (joinTape g s f) := by
    rw [eq] at su
    exact su.drop (drops_next _ (drops_start _))
  have sf := sj.drop drop
  have sg := sj.cut (c := g) ⟨s,f,metaSpan mdata,rfl⟩
  have bound := lt_of_lt_of_le (checkedLow hf.2.1) (segmentLe sf)
  have l : lt b (impCode c b) :=
    lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)
  exact ⟨lt_trans l bound,r.mp bound (prev f hf.1 sf _ hf.2.1) (prev g hg.1 sg _ hg.2.1)⟩

private theorem minor (prev : Previous d C t n)
    (place : LTF.I.References.Place t t p j v) (hit : Segment d t)
    (side : RightCase (fun _ => True) t u v a) : C n a := by
  have sv := hit.drop place.2.2.choose_spec
  rcases side with h | ⟨c,s,y,b,eq,_,⟨w,cert⟩,h⟩
  · exact prev v h.1 sv a h.2.1
  exact prev c h.1 (sv.cut (c := c) ⟨s,u,certSpan cert,eq⟩) a h.2.1

theorem step (r : Rates d C k) (leaf : Origins d C o) (l : le o n)
    (prev : Previous d C t n) (hit : Segment d t) (ok : Checked t q) :
    C (add (add n k) k) q := by
  have high := le_trans l (le_trans (le_add_right n k) (le_add_right _ k))
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases h with
  | logic _ _ _ _ _ | zf _ _ _ | scheme _ _ _ =>
    exact r.weaken (fromOrigin leaf hit ok) high
  | mp z p i j a =>
    obtain ⟨_,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ ok rfl
    have big := major r prev pu hit lhs
    exact r.mp big.1 big.2 (r.weaken (minor prev pv hit rhs) (le_add_right ..))
  | gen z p i x a =>
    obtain ⟨_,eq,u,du,cu⟩ := generalization ok rfl
    have g := hit.drop (drops_next _ du)
    have less : lt u (row z (three 2 i x a) p) :=
      lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
    have bound := lt_of_lt_of_le (checkedLow ok) (segmentLe hit)
    rw [eq] at bound ⊢
    exact r.weaken (r.gen (x := x) bound (prev u less g a cu)) (le_add_right ..)

#print axioms step
end Rates
end LTF.TOP3.Command.Syntax
