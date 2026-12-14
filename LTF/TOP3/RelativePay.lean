import LTF.TOP3.RelativeEquality

/-! One step pays for comparison of a pair of discrepancies.
Transitivity costs two steps, independently of the membership rank. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l n r j x y z a b : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}

variable {A : Relation P r}

theorem Trace.okAt (e : Trace L n (image T j C) D) (a : P.ok (C (num 0)) x)
    (w : Row T h j) : P.ok (image T j C (num 0)) (P.push j x) :=
  P.valid a w (e.start.bound (zero_le _))

theorem Trace.shift (e : Trace L n (image T j C) D) (f : Front s h H C)
    (k : le r H) (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (w : Row T h j) (p : A.holds (x,y) C) :
    A.holds (P.push j x,P.push j y) (image T j C) :=
  A.move (x := (x,y)) (f.cut k) ⟨a,b⟩ w (e.start.bound k) p

theorem Trace.retain (e : Trace L n C D) (k : le r H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (p : A.holds (x,y) C) : A.holds (x,y) D :=
  e.carry (w := (x,y)) A k ⟨a,b⟩ p

theorem align (e : Trace L (S n) C D) (k : le (S (S r)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (o : P.ok (C (num 0)) z) (f : (same A).holds (x,y) C)
    (u : A.holds (z,x) C) :
    ∃ j G, Row T h j ∧ Trace L n (image T j C) G ∧
      A.holds (P.push j z,P.push j y) (image T j C) := by
  have l := lt_of_lt_of_le (lt_succ_self _) k
  have m := lt_trans (lt_succ_self _) l
  apply e.openAt (w := (z,y)) A m ⟨o,b⟩
  intro bad
  exact noMiss A (e.stop.cut k) (e.keep a) (e.keep b) (e.retain (A := same A) k a b f)
    ⟨z,e.keep o,e.retain (A := A) (le_of_lt m) o a u,bad⟩

private theorem compare (e : Trace L (S n) C D) (k : le (S (S r)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (same A).holds (x,y) C) (g : (same A).holds (y,z) C)
    (p : miss A C x z) : False := by
  obtain ⟨d,o,u,v⟩ := p
  obtain ⟨j,G,w,t,yes⟩ := align (A := A) e k a b o f u
  have l := le_of_lt (lt_of_lt_of_le (lt_succ_self _) k)
  exact noMiss A (t.start.cut k) (t.okAt b w) (t.okAt c w)
    (t.shift (A := same A) e.start k b c w g)
    ⟨_,t.okAt o w,yes,t.shift (A := A.deny) e.start l o c w v⟩

theorem sameAfter (e : Trace L (S (S n)) C D) (k : le (S (S r)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (same A).holds (x,y) C) (g : (same A).holds (y,z) C) :
    (same A).holds (x,z) D := by
  apply Classical.byContradiction
  intro no
  have l := k
  have h := lt_of_lt_of_le (lt_succ_self _) k
  obtain ⟨j,G,w,t,hit⟩ := e.openAt (w := (x,z)) (differs A) h ⟨a,c⟩ no
  have left := t.shift (A := same A) e.start l a b w f
  have right := t.shift (A := same A) e.start l b c w g
  exact Or.elim hit
    (compare (A := A) t l (t.okAt a w) (t.okAt b w) (t.okAt c w) left right)
    (compare (A := A) t l (t.okAt c w) (t.okAt b w) (t.okAt a w)
      (sameSymm A right) (sameSymm A left))

theorem trans (e : Trace L (S (S n)) C D) (k : lt (S (S r)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (same A).holds (x,y) C) (g : (same A).holds (y,z) C)
    (p : (same A).deny.holds (x,z) C) : False := by
  have m := succ_le_of_lt k
  exact (same A).clash (x := (x,z)) (e.stop.cut m) ⟨e.keep a,e.keep c⟩
    (sameAfter (A := A) e (le_of_lt k) a b c f g) (e.retain (A := (same A).deny) m a c p)

#print axioms trans
end LTF.TOP3.Command.Relative
