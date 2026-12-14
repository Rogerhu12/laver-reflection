import LTF.TOP3.RelativeCompare

/-! Read a separating raw member before the end of the available
trace. All remaining steps may still be used at the same age. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

namespace Scale
variable (J : Scale L R A m)


theorem compareEarly (J : Scale L R A m) (q : le i m)
    (hk : le k m) (u : le k (S i))
    (e : Trace L (S (S (S (S n)))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (no : ¬ (J.level k).holds (x,y) D) :
    ∃ j F G, Row T h j ∧ Trace L (S (S (S (num 0)))) (image T j C) F ∧
      Trace L n F G ∧
      (J.Apart i F (P.push j x) (P.push j y) ∨ J.Apart i F (P.push j y) (P.push j x)) := by
  have split : ∀ {j G}, Row T h j → Trace L (S (S (S n))) (image T j C) G →
      ∃ F, Trace L (S (S (S (num 0)))) (image T j C) F ∧ Trace L n F G := by
    intro j G w f
    have t : Trace L (add (S (S (S (num 0)))) n) (image T j C) G := by
      rw [succ_add,succ_add,succ_add,zero_add]
      exact f
    exact t.split (f.okAt a w)
  by_cases t : A.initial.holds (x,y) D
  · have someK : ∃ v, lt v k ∧ ¬ (same (J.mem v)).holds (x,y) D := by
      apply Classical.byContradiction
      intro z
      apply no
      exact (J.law hk (e.ends (J.low hk)) (e.keep a) (e.keep b)).mpr
        ⟨t,fun v l => Classical.byContradiction (fun f => z ⟨v,l,f⟩)⟩
    obtain ⟨v,l,f⟩ := someK
    have g := lt_of_lt_of_le (lt_succ_self _) (le_trans (spanStep l) (J.low hk))
    obtain ⟨j,G,w,r,z⟩ := e.openAt (w := (x,y)) (differs (J.mem v)) g ⟨a,b⟩ f
    have vi := lt_succ.mp (lt_of_lt_of_le l u)
    obtain ⟨F,f',g'⟩ := split w r
    exact ⟨j,F,G,w,f',g',Or.imp (J.fromShort q vi f' (r.okAt a w) (r.okAt b w))
      (J.fromShort q vi f' (r.okAt b w) (r.okAt a w)) z⟩
  obtain ⟨j,G,w,r,z⟩ := e.openAt (w := (x,y)) A.diff
    (lt_of_lt_of_le (lt_succ_self _) J.start) ⟨a,b⟩ t
  obtain ⟨F,f',g'⟩ := split w r
  exact ⟨j,F,G,w,f',g',Or.imp (J.fromLengths q f' (r.okAt a w) (r.okAt b w))
    (J.fromLengths q f' (r.okAt b w) (r.okAt a w)) z⟩

#print axioms compareEarly
end Scale
end LTF.TOP3.Command.Relative
