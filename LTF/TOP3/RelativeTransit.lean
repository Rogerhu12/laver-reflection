import LTF.TOP3.RelativeGround

/-! Three steps suffice for transitivity at any single index.
Two give transitivity of the compared observations, and the third
gives literal equality if both endpoints are old. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

theorem after (J : Tower L R g m) (d : le i m) (e : Trace L (S (S (S n))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (p : (J.level i).holds (x,y) C) (q : (J.level i).holds (y,z) C) :
    (J.level i).holds (x,z) D := by
  have f := e.starts (J.low d)
  have last := e.ends (J.low d)
  rcases zero_or_succ i with rfl|⟨k,rfl⟩
  · obtain ⟨l,u,h⟩ := (J.base f a b).mp p
    obtain ⟨v,o,w⟩ := (J.base f b c).mp q
    have y0 := le_antisymm u (zero_le _)
    exact (J.base last (e.keep a) (e.keep c)).mpr
      ⟨l,o,fun x0 z0 => (h x0 y0).trans (w y0 z0)⟩
  obtain ⟨g,t⟩ := (J.next d f a b).mp p
  obtain ⟨h,u⟩ := (J.next d f b c).mp q
  apply (J.next d last (e.keep a) (e.keep c)).mpr
  refine ⟨⟨g.1,h.2.1,?_⟩,sameAfter (A := J.mem k) e (J.enough d) a b c t u⟩
  obtain ⟨w,v,startToFinish,rfl,rfl,_,_⟩ := e.realize a
  obtain ⟨z',l,r⟩ := Point.splitEnd startToFinish
  have first := Trace.ofStep l
  have second := Trace.ofStep r
  rw [numeral 0] at second
  exact fun x0 z0 => J.oldPair d second (first.keep a) (first.keep c) x0 z0
    (sameAfter (A := J.mem k) first (J.enough d) a b c t u)

theorem conflict (J : Tower L R g m) (d : le i m) (e : Trace L (S (S (S n))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (p : (J.level i).holds (x,y) C) (q : (J.level i).holds (y,z) C)
    (w : (J.level i).deny.holds (x,z) C) : False := by
  have hi := succ_le_of_lt (lt_of_le_of_lt (twiceLe d) J.high)
  exact (J.level i).clash (x := (x,z)) (e.stop.cut hi) ⟨e.keep a,e.keep c⟩
    (J.after d e a b c p q) (e.retain (A := (J.level i).deny) hi a c w)

theorem firstArg (J : Tower L R g m) (d : le i m) (e : Trace L (S (S (S n))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (p : (J.level i).holds (x,y) C) (q : (J.mem i).holds (y,z) C)
    (w : (J.mem i).deny.holds (x,z) C) : False := by
  obtain ⟨v,f,t⟩ := q
  have hi := succ_le_of_lt (lt_of_le_of_lt (twiceLe d) J.high)
  exact J.conflict d e a b (R.member c f) p t (excludes R (J.level i) (e.start.cut hi) c f w)

theorem nextRaw (J : Tower L R g m) (d : le (S i) m) (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (p : (J.level (S i)).holds (x,y) C) (q : raw (C (num 0)) z x) :
    ∃ j G, Row T h j ∧ Trace L n (image T j C) G ∧
      (J.mem i).holds (P.push j z,P.push j y) (image T j C) := by
  obtain ⟨g,u⟩ := (J.next d (e.starts (J.low d)) a b).mp p
  have l := le_of_lt (lt_of_lt_of_le (lt_succ_self _) d)
  exact align (A := J.mem i) e (J.enough d) a b (R.member a q) u (J.hit l e a g.1 q)

#print axioms after
#print axioms nextRaw
end Tower
end LTF.TOP3.Command.Relative
