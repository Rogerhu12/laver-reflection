import LTF.TOP3.RelativeLowerAlign
import LTF.TOP3.CommandEx

/-! Both argument positions of both atoms at rank one. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n j x y z u v : M} {T : Table s t}
  {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop}

theorem lowSplit (e : Trace L (num 7) C D) (o : P.ok (C (num 0)) x) :
    ∃ F, Trace L (S (S (num 0))) C F ∧ Trace L (S (S (num 3))) F D := by
  obtain ⟨u,v,t,rfl,rfl,_,_⟩ := e.realize o
  obtain ⟨w,f,g⟩ := Frame.parts (F := Point.frame L P) (w := u) (v := v) (i := 2) (j := 5) t
  rw [numeral 1,numeral 0] at f
  rw [numeral 4,numeral 3] at g
  exact ⟨_,Trace.ofStep f,Trace.ofStep g⟩

variable (R : Rows P raw) (down : Down P raw)

theorem lowYes (f : Front s h (S (num 0)) C) (b : P.ok (C (num 0)) y)
    (m : raw (C (num 0)) x y) : (lowMem R down).holds (x,y) C :=
  ⟨x,m,lowRefl R down f (R.member b m)⟩

theorem lowSubstitute (hi : lt (S (num 0)) H) {u : M} (e : Trace L (num 7) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) u) (d : P.ok (C (num 0)) z)
    (p : (lowEq R down).holds (x,u) C) (q : (lowEq R down).holds (y,z) C)
    (yes : (lowEq R down).holds (x,y) C) (no : (lowEq R down).deny.holds (u,z) C) : False := by
  obtain ⟨F,t,f⟩ := lowSplit e a
  have k := le_of_lt hi
  have w := lowAfter R down t k c a b (lowSymm R down p) yes
  exact lowTrans R down f hi (t.keep c) (t.keep b) (t.keep d) w
    (t.retain (A := lowEq R down) k b d q) (t.retain (A := (lowEq R down).deny) (succ_le_of_lt hi) c d no)

theorem lowSet (hi : lt (S (num 0)) H) (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) z) (p : (lowEq R down).holds (y,z) C)
    (yes : (lowMem R down).holds (x,y) C) (no : (lowMem R down).deny.holds (x,z) C) :
    False := by
  obtain ⟨d,k,g⟩ := yes
  have o := R.member b k
  obtain ⟨j,G,w,l,h⟩ := lowAlign R down e (le_of_lt hi) b c o p k
  have m := succ_le_of_lt hi
  exact (lowMem R down).clash (x := (P.push j x,P.push j z)) (l.start.cut m)
    ⟨l.okAt a w,l.okAt c w⟩
    ⟨_,h,l.shift (A := lowEq R down) e.start (le_of_lt hi) a o w g⟩
    (l.shift (A := (lowMem R down).deny) e.start m a c w no)

theorem lowMember (hi : lt (S (num 0)) H) {u : M} (e : Trace L (num 7) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) u) (d : P.ok (C (num 0)) z)
    (p : (lowEq R down).holds (x,u) C) (q : (lowEq R down).holds (y,z) C)
    (yes : (lowMem R down).holds (x,y) C) (no : (lowMem R down).deny.holds (u,z) C) : False := by
  obtain ⟨v,sr,g⟩ := yes
  obtain ⟨F,t,f⟩ := lowSplit e a
  have rel := lowAfter R down t (le_of_lt hi) c a (R.member b sr)
    (lowSymm R down p) g
  have rise := le_of_lt (t.forward.before (zero_le _) (zero_le _))
  have r' := R.up b rise (t.stop.bound (zero_le _)) sr
  exact lowSet R down hi f (t.keep c) (t.keep b) (t.keep d)
    (t.retain (A := lowEq R down) (le_of_lt hi) b d q) ⟨v,r',rel⟩
    (t.retain (A := (lowMem R down).deny) (succ_le_of_lt hi) c d no)

#print axioms lowSubstitute
#print axioms lowMember
end LTF.TOP3.Command.Relative
