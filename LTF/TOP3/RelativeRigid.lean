import LTF.TOP3.RelativeAgreement
import LTF.TOP3.LookBuild
import LTF.TOP3.NameTrace

/-! Literal reading is recovered first for numeral labels. The
remaining statements in this file require an explicit class of
original names on which the selected index is faithful. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

open H6.Names (mem)
open Names (Ok Depth Bounded beta omega Pairing)
open Heredity (Original)
variable {rank : M → M} {B : M → Prop}

def Numbers (x : M) := ∃ n, x = beta n

structure Rigid (J : Scale L R A m) (i : M) (B : M → Prop) : Prop where
  fixed : ∀ {u x j}, le h u → Ok s u x → B x → Row T h j → lt (T.action j u) s →
    P.push j x = x
  literal : ∀ {C x y}, Seen L (spanSize i) C → Ok s (C (num 0)) x → Ok s (C (num 0)) y →
    B x → B y → (J.level i).holds (x,y) C → x = y

namespace Rigid
variable {J : Scale L R A m}

theorem numbers (J : Scale L R A m) (o : Original P raw rank)
    (pos : lt (num 0) h) (d : le i m) : Rigid J i Numbers := by
  constructor
  · rintro u x j l a ⟨k,rfl⟩ w b
    rw [o.step a w b,Names.betaPush pos (lt_of_le_of_lt l a.1) w]
  rintro C x y f a b ⟨k,rfl⟩ ⟨n,rfl⟩ t
  have p := ((J.law d f (o.first.mpr a).1 (o.first.mpr b).1).mp t).1
  have g := (f.front (J.low d)).cut (spanStart _)
  by_cases l : lt k n
  · exact (A.diff.clash (x := (beta k,beta n)) g ⟨(o.first.mpr a).1,(o.first.mpr b).1⟩
      (.inr (A.betaGap o pos g.start b l)) p).elim
  rcases le_of_not_lt l with l|rfl
  · exact (A.diff.clash (x := (beta k,beta n)) g ⟨(o.first.mpr a).1,(o.first.mpr b).1⟩
      (.inl (A.betaGap o pos g.start a l)) p).elim
  rfl

theorem higher (d : le k m) (q : le i k) (o : Original P raw rank)
    (r : Rigid J i B) : Rigid J k B := by
  refine ⟨fun l a t w b => r.fixed l a t w b,?_⟩
  intro C x y f a b g h t
  exact r.literal (f.cut (J.low d) (spanLe q)) a b g h
    (J.restrict d q f (o.first.mpr a).1 (o.first.mpr b).1 t)

theorem reject (r : Rigid J i B) (d : le i m)
    (f : Seen L (S (spanSize i)) C) (a : Ok s (C (num 0)) x)
    (b : Ok s (C (num 0)) y) (x' : B x) (y' : B y) (v : x ≠ y) :
    (J.level i).deny.holds (x,y) C := by
  intro j w l eq
  have g := f.front (J.forbid d)
  have k := (g.map l).bound (zero_le _)
  have q := T.act_ge (le_of_lt a.1) j
  change (J.level i).holds (P.push j x,P.push j y) _ at eq
  rw [r.fixed g.start a x' w k,r.fixed g.start b y' w k] at eq
  exact v (r.literal ((f.map w l).cut (J.forbid d) (le_of_lt (lt_succ_self _)))
    ⟨k,a.2.mono q q⟩ ⟨k,b.2.mono q q⟩ x' y' eq)

theorem unique (r : Rigid J i B) (o : Original P raw rank) (d : le i m)
    (e : Trace L (S (S n)) C D) (t : P.ok (C (num 0)) z)
    (a : Ok s (C (num 0)) x) (b : Ok s (C (num 0)) y)
    (x' : B x) (y' : B y) (p : (J.level i).holds (z,x) C)
    (q : (J.level i).holds (z,y) C) : x = y := by
  have v := le_of_lt (e.forward.before (zero_le _) (zero_le _))
  have k := e.stop.bound (zero_le _)
  have l := (o.first.mpr a).1
  exact r.literal (e.ends (J.low d)) ⟨k,a.2.mono v v⟩ ⟨k,b.2.mono v v⟩ x' y'
    (J.after d e l t (o.first.mpr b).1
      (J.symm d (e.starts (J.low d)) t l p) q)

#print axioms numbers
#print axioms unique
end Rigid
end LTF.TOP3.Command.Relative
