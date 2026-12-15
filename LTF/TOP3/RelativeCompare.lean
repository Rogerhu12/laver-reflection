import LTF.TOP3.RelativeAgreement

/-! At any later comparison index a witnessed difference still
separates a genuine member from the other set. This uses no
induction on the ranks of the two objects. -/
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

def Apart (J : Scale L R A m) (i : M) (C : M → M) (x y : M) :=
  ∃ z, raw (C (num 0)) z x ∧ (J.mem i).deny.holds (z,y) C

theorem fromShort (J : Scale L R A m) (q : le i m) (h : le k i)
    (e : Trace L (S (S (S n))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (t : miss (J.mem k) C x y) : J.Apart i D x y := by
  obtain ⟨w,o,⟨v,f,p⟩,d⟩ := t
  have l := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  have v' := R.member a f
  refine ⟨v,R.up a l (e.stop.bound (zero_le _)) f,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨j,G,z,r,hit⟩ := e.openAt (w := (v,y)) (J.mem i)
    (lt_of_le_of_lt (spanLe q) J.high) ⟨v',b⟩ no
  have hk := le_trans h q
  have ve := r.okAt v' z
  have be := r.okAt b z
  exact J.leftArg hk r (r.okAt o z) ve be
    (r.shift (A := J.level k) e.start (J.low hk) o v' z p)
    (J.restrictMem q h (r.starts (J.low q)) ve be hit)
    (r.shift (A := (J.mem k).deny) e.start (J.forbid hk) o b z d)

theorem fromLengths (J : Scale L R A m) (q : le i m)
    (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (t : A.gap (C (num 0)) x y) : J.Apart i D x y := by
  have sl := succ_le_of_lt (lt_of_le_of_lt (spanStart _) J.high)
  obtain ⟨v,f,d⟩ := A.lowerGap R (e.start.cut sl) a b t
  have l := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  have o := R.member a f
  refine ⟨v,R.up a l (e.stop.bound (zero_le _)) f,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨j,G,z,r,hit⟩ := e.openAt (w := (v,y)) (J.mem i)
    (lt_of_le_of_lt (spanLe q) J.high) ⟨o,b⟩ no
  have u := r.okAt o z
  have v' := r.okAt b z
  have w := r.shift (A := (through R A.initial).deny) e.start sl o b z d
  obtain ⟨a',f',p⟩ := hit
  exact (through R A.initial).clash (x := (P.push j v,P.push j y))
    (r.start.cut sl) ⟨u,v'⟩
    ⟨a',f',((J.law q (r.starts (J.low q)) u (R.member v' f')).mp p).1⟩ w

theorem compare (J : Scale L R A m) (q : le i m) (u : le k i)
    (e : Trace L (S (S (S (S n)))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (no : ¬ (J.level k).holds (x,y) D) :
    ∃ j G, Row T h j ∧ Trace L (S (S (S n))) (image T j C) G ∧
      (J.Apart i G (P.push j x) (P.push j y) ∨ J.Apart i G (P.push j y) (P.push j x)) := by
  have h := le_trans u q
  by_cases t : A.initial.holds (x,y) D
  · have someK : ∃ v, lt v k ∧ ¬ (same (J.mem v)).holds (x,y) D := by
      apply Classical.byContradiction
      intro z
      apply no
      exact (J.law h (e.ends (J.low h)) (e.keep a) (e.keep b)).mpr
        ⟨t,fun v l => Classical.byContradiction (fun f => z ⟨v,l,f⟩)⟩
    obtain ⟨v,l,f⟩ := someK
    have g := lt_of_lt_of_le (lt_succ_self _) (le_trans (spanStep l) (J.low h))
    obtain ⟨j,G,w,r,z⟩ := e.openAt (w := (x,y)) (differs (J.mem v)) g ⟨a,b⟩ f
    have vi := le_trans (le_of_lt l) u
    exact ⟨j,G,w,r,Or.imp (J.fromShort q vi r (r.okAt a w) (r.okAt b w))
      (J.fromShort q vi r (r.okAt b w) (r.okAt a w)) z⟩
  obtain ⟨j,G,w,r,z⟩ := e.openAt (w := (x,y)) A.diff
    (lt_of_lt_of_le (lt_succ_self _) J.start) ⟨a,b⟩ t
  exact ⟨j,G,w,r,Or.imp (J.fromLengths q r (r.okAt a w) (r.okAt b w))
    (J.fromLengths q r (r.okAt b w) (r.okAt a w)) z⟩

#print axioms compare
end Scale
end LTF.TOP3.Command.Relative
