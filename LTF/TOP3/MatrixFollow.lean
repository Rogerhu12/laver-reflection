import LTF.TOP3.MatrixDeny

/-! Moving the physical row and following a trace can also be
observed at an unchanged age. This yields a continuation for
tests, without claiming a simultaneous walk of that duration. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j} {q : M}


open Relative (Relation Seen through)
variable {C₀ D₀ : M → M}

def LateShift (w z : StateAt L P K j) (i : M) :=
  Row T h i ∧ le (T.action i (w.1.col (num 0))) (z.1.col (num 0)) ∧
    z.1.arg = P.push i w.1.arg

theorem Loaded.late (a : Loaded p w r x) (m : LateShift w z i) :
    Loaded p z r (P.push i x) := by
  have top := lt_of_le_of_lt m.2.1 (z.1.front.bound (zero_le _))
  unfold Loaded
  rw [m.2.2]
  exact Env.moved p w.1.valid m.1 top a

theorem followAt (q : le (add R j) H) (w : StateAt L (slots p d) K j)
    (row : Row T h i) (path : Trace L n (image T i w.1.col) D₀) :
    ∃ z, Further R w z ∧ z.1.col = D₀ ∧ z.2 = w.2 ∧ LateShift w z i := by
  have ok := path.okAt w.1.valid row
  obtain ⟨_,y,_,_,dst,_,arg⟩ := path.realize (P := slots p d) ok
  have e := (Stack.laws K j).1 _ w.2.property
  have k := ((Stack.laws K j).2.2.2.1 _ _ _ w.2.property w.2.property e).1
  refine ⟨(y,w.2),⟨k,?_⟩,dst,rfl,?_⟩
  · intro F h
    change F.holds y.arg y.col
    rw [dst,arg]
    exact path.carry F q ok (F.move (w.1.front.cut q) w.1.valid row (path.start.bound q) h)
  refine ⟨row,?_,arg⟩
  change le (image T i w.1.col (num 0)) (y.col (num 0))
  rw [dst]
  rcases zero_or_succ n with rfl|⟨n,rfl⟩
  · obtain ⟨u,j,_,_,a,b⟩ := path.source
    rw [b,add_zero,← a]
    exact le_refl _
  exact le_of_lt (path.forward.before (zero_le _) (zero_le _))

theorem follow (q : le (add R j) H) (w : StateAt L (slots p d) K j)
    (row : Row T h i) (path : Trace L n (image T i w.1.col) D₀) :
    ∃ z, Further R w z ∧ z.1.col = D₀ ∧ z.2 = w.2 ∧
      ∀ r x, Loaded p w r x → Loaded p z r (P.push i x) := by
  obtain ⟨z,h,t,b,m⟩ := followAt q w row path
  exact ⟨z,h,t,b,fun _ _ a => a.late m⟩

theorem noAtHigher {c : M} (J : Scale L E A (S K)) (q : le k (S K)) (l : le c k)
    (f : Seen L H C₀)
    (a : P.ok (C₀ (num 0)) x) (b : P.ok (C₀ (num 0)) y)
    (no : (J.mem c).deny.holds (x,y) C₀) : (J.mem k).deny.holds (x,y) C₀ := by
  intro i row lim yes
  have v := ((f.front (le_refl _)).cut (J.forbid q)).map lim
  have seen := (f.cut (le_refl _) (J.low q)).map row (v.bound (le_of_lt (lt_succ_self _)))
  have sm := (seen.front (J.low q)).bound (zero_le _)
  exact no i row (v.bound (Scale.incLe (spanLe l)))
    (J.restrictMem q l seen (P.valid a row sm) (P.valid b row sm) yes)

#print axioms follow
#print axioms noAtHigher
end LTF.TOP3.Command.Age.Matrix