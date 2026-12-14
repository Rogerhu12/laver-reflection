import LTF.TOP3.RelativeAliases
import LTF.TOP3.NameTrace

/-! A raw representative of an element of an old recursion graph is
itself a real entry. If the two projected operands have old numeral
representatives, three more steps determine their values. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Names (beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n i j x y z a b r u v : M}
  {T : Table s t} {L : Series T h H l} {C D : M → M} {p : lt (num 0) h}

namespace Alias
open Names.Recursion (TableOf)

theorem excluded (r : Alias T p C x a) (t : Alias T p C y b)
    (e : Trace L (S (S (S (S n)))) C D) (hi : lt (S (num 0)) H)
    (no : ¬ H6.Names.mem a b) : (complete T p).deny.holds (x,y) D := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨j,G,w,g,q⟩ := e.openAt (w := (x,y)) (complete T p) hi ⟨r.ok,t.ok⟩ neg
  have l := le_of_lt hi
  have f := e.start.cut l
  have m := g.start.bound l
  have a' := r.move f w m
  have b' := t.move f w m
  exact no ((Names.respects p r.old t.old w (g.start.bound (zero_le _))).2.mpr
    (a'.correct b' g l q))

theorem possible (r : Alias T p C x a) (t : Alias T p C y b)
    (e : Trace L (S n) C D) (hi : lt (S (num 0)) H)
    (yes : H6.Names.mem a b) : ¬ (complete T p).deny.holds (x,y) C := by
  have m : extra T p (C (num 0)) a b := .inl ⟨(Names.finite T p).small t.old,r.old,yes⟩
  exact lowSet (enlarged T p) (extraDown T p) hi e r.ok (.inl t.old) t.ok
    (lowSymm (enlarged T p) (extraDown T p) t.eq) ⟨a,m,r.eq⟩

theorem numeral (r : Alias T p C x (beta i)) (t : Alias T p C x (beta j))
    (e : Trace L (S (S (S n))) C D) (hi : le (S (num 0)) H) : i = j :=
  (H6.Names.ord_inj (r.unique t e hi)).2

theorem numeralMove (r : Alias T p C x (beta i)) (f : Front s h (S (num 0)) C)
    (w : Row T h j) (m : lt (T.action j (C (S (num 0)))) s) :
    Alias T p (image T j C) ((large T p).push j x) (beta i) := by
  have a := r.move f w m
  rwa [Names.betaPush p (lt_of_le_of_lt f.start (f.bound (zero_le _))) w] at a

variable {F : M → M} {k c : M}

theorem graphMember (r : Alias T p C y c) (g : TableOf F k c)
    (f : Front s h (S (num 0)) C) (o : (large T p).ok (C (num 0)) x)
    (yes : (complete T p).holds (x,y) C) :
    ∃ i z, le i k ∧ Alias T p C x z ∧
      G.OP H6.Names.mem (beta i) (beta (F i)) z := by
  obtain ⟨z,h,t⟩ := r.extract f o yes
  obtain ⟨i,l,read⟩ := g.2 z t
  exact ⟨i,z,l,h,read⟩

theorem graphValue (r : Alias T p C y c) (g : TableOf F k c)
    (q : Alias T p C x z) (rd : G.OP H6.Names.mem (beta i) a z)
    (e : Trace L (S (S (S n))) C D) (hi : le (S (num 0)) H)
    (yes : (complete T p).holds (x,y) C) : a = beta (F i) :=
  g.read ⟨z,q.correct r e hi yes,rd⟩

#print axioms graphValue
#print axioms excluded
end Alias
end LTF.TOP3.Command.Relative
