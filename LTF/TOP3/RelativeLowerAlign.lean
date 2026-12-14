import LTF.TOP3.RelativeLower

/-! An endpoint witness uses only its first coordinate. The same row
is then available on the whole preceding interval. Both labels have
already been transported at its start, so downward restriction applies
to precisely those two labels. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n j x y z u v : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop}

theorem Trace.beforeLast (e : Trace L (S n) C D) (a : P.ok (C (num 0)) x)
    (w : Row T h j) (m : lt (T.action j (D (num 0))) s) :
    ∃ G, Trace L n (image T j C) G := by
  obtain ⟨u,v,t,rfl,rfl,_,_⟩ := e.realize a
  obtain ⟨r,f,g⟩ := Point.splitEnd t
  have pre := (Point.forward g zero_lt_one).before (le_refl _) (zero_le _)
  obtain ⟨y,z,_,h,k,_⟩ :=
    Point.stepImage f w (lt_of_le_of_lt (T.act_mono (le_of_lt pre)) m)
  exact ⟨z.col,by rw [← k]; exact Trace.ofStep h⟩

variable (R : Rows P raw) (down : Down P raw)

theorem lowAlign (e : Trace L (S n) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (o : P.ok (C (num 0)) z) (f : (lowEq R down).holds (x,y) C)
    (t : raw (C (num 0)) z x) :
    ∃ j G, Row T h j ∧ Trace L n (image T j C) G ∧
      raw (T.action j (C (num 0))) (P.push j z) (P.push j y) := by
  have m := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  apply Classical.byContradiction
  intro no
  apply noLowMiss R down (e.stop.cut k) (e.keep a) (e.keep b)
    (e.retain (A := lowEq R down) k a b f)
  refine ⟨z,e.keep o,R.up a m (e.stop.bound (zero_le _)) t,?_⟩
  intro j w h hit
  obtain ⟨G,g⟩ := e.beforeLast a w h
  exact no ⟨j,G,w,g,down (g.okAt o w) (g.okAt b w) (T.act_mono m) h hit⟩

private theorem lowCompare (e : Trace L (S n) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (lowEq R down).holds (x,y) C) (g : (lowEq R down).holds (y,z) C)
    (p : lowMiss P raw (C (num 0)) x z) : False := by
  obtain ⟨d,o,i,v⟩ := p
  obtain ⟨j,G,w,t,yes⟩ := lowAlign R down e k a b o f i
  exact noLowMiss R down (t.start.cut k) (t.okAt b w) (t.okAt c w)
    (t.shift (A := lowEq R down) e.start k b c w g)
    ⟨_,t.okAt o w,yes,lowBad.move o c w v⟩

theorem lowAfter (e : Trace L (S (S n)) C D) (k : le (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (lowEq R down).holds (x,y) C) (g : (lowEq R down).holds (y,z) C) :
    (lowEq R down).holds (x,z) D := by
  apply Classical.byContradiction
  intro no
  have h := lt_of_lt_of_le (lt_succ_self _) k
  obtain ⟨j,G,w,t,hit⟩ := e.openAt (w := (x,z)) (lowDiff R down) h ⟨a,c⟩ no
  have left := t.shift (A := lowEq R down) e.start k a b w f
  have right := t.shift (A := lowEq R down) e.start k b c w g
  exact Or.elim hit
    (lowCompare R down t k (t.okAt a w) (t.okAt b w) (t.okAt c w) left right)
    (lowCompare R down t k (t.okAt c w) (t.okAt b w) (t.okAt a w)
      (lowSymm R down right) (lowSymm R down left))

theorem lowTrans (e : Trace L (S (S n)) C D) (k : lt (S (num 0)) H)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y) (c : P.ok (C (num 0)) z)
    (f : (lowEq R down).holds (x,y) C) (g : (lowEq R down).holds (y,z) C)
    (p : (lowEq R down).deny.holds (x,z) C) : False := by
  have m := succ_le_of_lt k
  exact (lowEq R down).clash (x := (x,z)) (e.stop.cut m) ⟨e.keep a,e.keep c⟩
    (lowAfter R down e (le_of_lt k) a b c f g)
    (e.retain (A := (lowEq R down).deny) m a c p)

#print axioms lowAlign
#print axioms lowAfter
#print axioms lowTrans
end LTF.TOP3.Command.Relative
