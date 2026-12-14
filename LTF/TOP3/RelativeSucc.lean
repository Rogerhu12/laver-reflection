import LTF.TOP3.RelativeNumerals

/-! If a label cannot lie in the genuine successor, then it can
neither equal nor belong to a representative of the predecessor.
Three steps suffice for both actual rejected comparisons. -/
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

namespace Scale
variable (J : Scale L R A m)

theorem succMissing (J : Scale L R A m) (o : Original P raw rank) (pos : lt (num 0) h)
    (q : le i m) (l : lt k i) (e : Trace L (S (S (S r))) C D)
    (a : P.ok (C (num 0)) x) (b : P.ok (C (num 0)) y)
    (u : Ok s (C (num 0)) (beta n)) (v : Ok s (C (num 0)) (beta (S n)))
    (p : (J.level i).holds (y,beta n) C)
    (no : (J.mem k).deny.holds (x,beta (S n)) C) :
    (J.mem k).deny.holds (x,y) D ∧ (J.level i).deny.holds (x,y) D := by
  have lim := le_of_lt (lt_of_lt_of_le l q)
  have xn := (o.first.mpr u).1
  have sn := (o.first.mpr v).1
  have start := lt_of_le_of_lt e.start.start u.1
  have cut : (J.mem k).deny.holds (x,beta n) C := by
    intro j row sm hit
    have g := ((e.start.cut (J.forbid lim)).map sm)
    have top := g.bound (zero_le _)
    have ge := T.act_ge (le_of_lt u.1) j
    apply no j row sm
    change (J.mem k).holds (P.push j x,P.push j (beta (S n))) (image T j C)
    change (J.mem k).holds (P.push j x,P.push j (beta n)) (image T j C) at hit
    rw [o.step u row top,Names.betaPush pos start row] at hit
    rw [o.step v row top,Names.betaPush pos start row]
    obtain ⟨z,f,r⟩ := (J.atBeta o (n := n) ⟨top,u.2.mono ge ge⟩).mp hit
    exact (J.atBeta o (n := S n) ⟨top,v.2.mono ge ge⟩).mpr
      ⟨z,lt_trans f (lt_succ_self n),r⟩
  constructor
  · apply Classical.byContradiction
    intro g
    obtain ⟨j,G,row,t,yes⟩ := e.openAt (w := (x,y)) (J.mem k)
      (lt_of_le_of_lt (spanLe lim) J.high) ⟨a,b⟩ g
    obtain ⟨w,F,row',f,moved⟩ := J.rightArg q l t (t.okAt a row)
      (t.okAt b row) (t.okAt xn row)
      (t.shift (A := J.level i) e.start (J.low q) b xn row p) yes
    exact (t.shift (A := (J.mem k).deny) e.start (J.forbid lim) a xn row cut)
      _ row' (f.start.bound (J.forbid lim)) moved
  apply Classical.byContradiction
  intro g
  obtain ⟨j,G,row,t,yes⟩ := e.openAt (w := (x,y)) (J.level i)
    (lt_of_le_of_lt (spanLe q) J.high) ⟨a,b⟩ g
  have missing := Relative.excludes (x := x) (z := beta n) R (J.level k) (e.start.cut (J.forbid lim)) sn
    ((Look.betaEdge o v).mpr ⟨n,lt_succ_self _,rfl⟩) no
  have f := le_of_lt l
  exact J.trans lim t (t.okAt a row) (t.okAt b row) (t.okAt xn row)
    (J.restrict q f (t.starts (J.low q)) (t.okAt a row) (t.okAt b row) yes)
    (t.shift (A := J.level k) e.start (J.low lim) b xn row
      (J.restrict q f (e.starts (J.low q)) b xn p))
    (t.shift (A := (J.level k).deny) e.start (J.forbid lim) a xn row missing)

#print axioms succMissing
end Scale
end LTF.TOP3.Command.Relative
