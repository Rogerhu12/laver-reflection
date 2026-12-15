import LTF.TOP3.WireRoom

/-! Invoke full segment induction only on the premises of the
final line. The remaining room pays for the output before the
validity test begins. -/
namespace LTF.TOP3.Wire
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M]
variable {d t q p i j a u v x o b : M} {C : M → M → Prop}

def Charged (d : M) (C : M → M → Prop) :=
  ∀ q o, Occurs d q o → Checked (row q (one 0 o) (num 0)) q → C (price q o) q

theorem Charged.each (leaf : Charged d C) (r : Rules d C) : Each d C :=
  fun q o hit ok => r.weaken (leaf _ _ hit ok)
    (le_trans (le_add_right _ _) (amountRoom q (one 0 o) (num 0)))

private theorem atLeaf (leaf : Charged d C)
    (hit : Segment d (row u (one 0 o) p)) (ok : Checked (row u (one 0 o) p) q) :
    ∃ n, le (add n q) (row u (one 0 o) p) ∧ C n q := by
  obtain ⟨eq,h⟩ := Leaf.shorten ok rfl
  subst u
  obtain ⟨_,_,v,_,_,onTape,_⟩ := hit.wire (drops_start _)
  exact ⟨price q o,le_trans (amountRoom _ _ _) (singleLe ..),leaf q o ⟨_,v,onTape⟩ h⟩

theorem withOutput (r : Rules d C) (leaf : Charged d C)
    (hit : Segment d t) (ok : Checked t q) :
    ∃ n, le (add n q) t ∧ C n q := by
  have prev : Earlier d C t := fun _ _ sub _ proof => check r (leaf.each r) sub proof
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases h with
  | logic _ _ _ _ _ => exact atLeaf leaf hit ok
  | zf _ _ _ => exact atLeaf leaf hit ok
  | scheme _ _ _ => exact atLeaf leaf hit ok
  | mp z p i j a =>
    obtain ⟨eq,u,v,pu,pv,lhs,rhs⟩ := decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ ok rfl
    have big := majorUse r prev pu hit lhs
    have main := r.mp big.1 big.2 (minorUse r prev pv hit rhs)
    refine ⟨bill (bill p p) p,?_,main⟩
    rw [eq]
    exact le_trans (add_le_add_right (mpRoom ..) _) (amountRoom ..)
  | gen z p i x a =>
    obtain ⟨head,eq,u,du,cu⟩ := generalization ok rfl
    have g := hit.drop (drops_next _ du)
    have less : lt u (row z (three 2 i x a) p) :=
      lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
    have bound := lt_of_lt_of_le (checkedLow ok) (segmentLe hit)
    have cost := le_trans (succMono (lt_succ.mp du.2.1)) (genRoom z (three 2 i x a) p)
    refine ⟨S u,?_,?_⟩
    · rw [head]
      exact le_trans (add_le_add_right cost _) (amountRoom ..)
    · rw [eq] at bound ⊢
      exact r.gen (prev u less g a cu) x bound

#print axioms withOutput
end LTF.TOP3.Wire
