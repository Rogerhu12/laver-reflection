import LTF.TOP3.AgeAtoms

/-! Paired replacements on a common column. Membership is tested
one observation below equality. The proof uses three columns for
membership and four for equality at every observation index. -/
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
open Age
variable {K : M} (J : Scale L R A (S K))

theorem replaceEq (q : le i (S K)) (e : Trace L (num 4) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) u) (d : P.ok (C (num 0)) z)
    (p : (J.level i).holds (x,u) C) (r : (J.level i).holds (y,z) C)
    (yes : (J.level i).holds (x,y) C)
    (no : (J.level i).deny.holds (u,z) C) : False := by
  have e' : Trace L (add (num 2) (num 2)) C D := by rw [← num_add]; exact e
  obtain ⟨G,left,right⟩ := e'.split a
  rw [numeral 1,numeral 0] at left right
  have back := J.symm q (e.starts (J.low q)) a c p
  exact J.trans q right (left.keep c) (left.keep b) (left.keep d)
    (J.after q left c a b back yes)
    (left.retain (A := J.level i) (J.low q) b d r)
    (left.retain (A := (J.level i).deny) (J.forbid q) c d no)

theorem replaceMem (q : le i (S K)) (l : lt k i)
    (e : Trace L (S (S (S n))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (c : P.ok (C (num 0)) u) (d : P.ok (C (num 0)) z)
    (p : (J.level i).holds (x,u) C) (r : (J.level i).holds (y,z) C)
    (yes : (J.mem k).holds (x,y) C)
    (no : (J.mem k).deny.holds (u,z) C) : False := by
  have low := le_of_lt l
  have atK := le_trans low q
  have seen := e.starts (J.low q)
  have back := J.restrict q low seen c a (J.symm q seen a c p)
  obtain ⟨j,G,w,t,v⟩ := J.rightArg q l e a b d r yes
  exact J.leftArg atK t (t.okAt c w) (t.okAt a w) (t.okAt d w)
    (t.shift (A := J.level k) e.start (J.low atK) c a w back) v
    (t.shift (A := (J.mem k).deny) e.start (J.forbid atK) c d w no)

def Disjoint (J : Scale L R A (S K))
    (B : Panel L (duo P) (bottom K) (spanSize (S K))) (n : M) :=
  ∀ {C D x y u z} (w : Dial K), Trace L n C D →
    P.ok (C (num 0)) x → P.ok (C (num 0)) y →
    P.ok (C (num 0)) u → P.ok (C (num 0)) z →
    (J.equals.read w.base).holds (x,u) C → (J.equals.read w.base).holds (y,z) C →
    (B.read w.base).holds (x,y) C → (B.excluded w).holds (u,z) C → False

theorem eqDisjoint : J.Disjoint J.equals (num 4) := by
  intro C D x y u z w e a b c d p q yes no
  exact J.replaceEq (incLe w.base.property) e a b c d p q yes
    (no w.base (le_refl w.base.val) w.ready)

theorem memDisjoint : J.Disjoint J.belongs (num 3) := by
  intro C D x y u z w e a b c d p q yes no
  rw [numeral 2,numeral 1,numeral 0] at e
  exact J.replaceMem (incLe w.base.property) (lt_succ_self _) e a b c d p q yes
    (no w.base (le_refl w.base.val) w.ready)

theorem memberAfter {w v : Dial K} (e : Trace L (S n) C D)
    (t : (dial K).Step (S n) w v) (a : P.ok (C (num 0)) x)
    (b : P.ok (C (num 0)) y) (yes : (J.belongs.read w.base).holds (x,y) C) :
    ∃ z, raw (C (num 0)) z y ∧ (J.equals.read v.base).holds (x,z) D := by
  obtain ⟨z,o,s⟩ := yes
  have atK := under w.base
  exact ⟨z,o,J.restrict atK (succ_le_of_lt (Age.smaller t)) (e.ends (J.low atK))
    (e.keep a) (e.keep (R.member b o))
    (e.retain (A := J.level w.base.val) (J.low atK) a (R.member b o) s)⟩

#print axioms eqDisjoint
#print axioms memDisjoint
#print axioms memberAfter
end Scale
end LTF.TOP3.Command.Relative
