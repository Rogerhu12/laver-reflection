import LTF.TOP3.MatrixClash
import LTF.TOP3.MatrixBook
import LTF.TOP3.AgeReplace

/-! Atomic readings are widened to the common height of the
comparison table. The value of the positive test is unchanged.
A negative reading at the wider height implies the original
negative test after one column transition. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots p d) K j}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

theorem narrowNo (q : le r R) (h : lt R H) (e : Trace L (S n) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (t : (Q.weaken q).deny.holds (x,y) C) :
    Q.deny.holds (x,y) D := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,G,f,s,yes⟩ := e.openAt (w := (x,y)) Q (lt_of_le_of_lt q h) ⟨a,b⟩ no
  exact t u f (s.start.bound (succ_le_of_lt h)) yes

theorem notNode {k : Nat} (p : k < 2) (i j : M) : ¬ Height.Nonleaf (LTF.H.pack k [i,j]) := by
  rintro (⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩)
  · have e : k = 2 := num_inj.mp (pair_inj h).1
    omega
  · have e : k = 3 := num_inj.mp (pair_inj h).1
    omega
  · have e : k = 4 := num_inj.mp (pair_inj h).1
    omega

theorem leafWide (q : lt R H) (h : ¬ Height.Nonleaf c) : Wide R H c := by
  obtain ⟨a,b⟩ := Rank.leafAt h
  unfold Wide
  rw [a,b,numeral 0,add_zero,add_succ,add_zero]
  exact ⟨le_of_lt q,succ_le_of_lt q⟩

variable (g : Book J U) (p : Env.Finite P b)
include g

theorem Book.eqRep (a : le k K) (d x y : M) :
    Rep L (query p d x y ((J.level (S k)).weaken (spanLe (Scale.incLe a))))
      (atomAt L raw U d b (equal x y) k) := by
  have q := Scale.incLe a
  have f := (inspectRep p d x y 0 (g.read _ q)).weaken (spanLe q) (le_of_lt J.high)
  intro i j z o
  apply Iff.trans _ (f o)
  exact or_iff_left (Env.Binary.miss (by decide : (1 : Nat) ≠ 0))

theorem Book.memRep (a : le k K) (d x y : M) :
    Rep L (query p d x y ((J.mem k).weaken (spanLe (le_trans a (le_of_lt (lt_succ_self _))))))
      (atomAt L raw U d b (LTF.H.pack 1 [x,y]) k) := by
  have q := le_trans a (le_of_lt (lt_succ_self _))
  have f := (inspectRep p d x y 1 ((g.read _ q).member E)).weaken (spanLe q) (le_of_lt J.high)
  intro i j z o
  apply Iff.trans _ (f o)
  exact or_iff_right (Env.Binary.miss (by decide : (0 : Nat) ≠ 1))

#print axioms narrowNo
#print axioms Book.eqRep
#print axioms Book.memRep
end LTF.TOP3.Command.Age.Matrix
