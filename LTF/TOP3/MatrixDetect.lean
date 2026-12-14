import LTF.TOP3.MatrixFollow

/-! A discrepancy can initially compare a nonliteral member
with a member of the other row. After three physical transitions
one may use a raw member as the witness. -/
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

open Relative (miss differs same)

def ApartAt (J : Scale L E A (S K)) (k : M) (C : M → M) (x y : M) :=
  ∃ i u, le i k ∧ raw (C (num 0)) u x ∧ (J.mem i).deny.holds (u,y) C

private theorem lowerZero (J : Scale L E A (S K)) (f : Seen L H C₀)
    (a : P.ok (C₀ (num 0)) x) (b : P.ok (C₀ (num 0)) y)
    (no : (through E A.initial).deny.holds (x,y) C₀) :
    (J.mem (num 0)).deny.holds (x,y) C₀ := by
  rintro i row lim ⟨u,yes,test⟩
  have q := zero_le (S K)
  have v := ((f.front (le_refl _)).cut (J.forbid q)).map lim
  have seen := (f.cut (le_refl _) (J.low q)).map row (v.bound (le_of_lt (lt_succ_self _)))
  have sm := (seen.front (J.low q)).bound (zero_le _)
  rw [Relative.spanZero] at lim
  exact no i row lim ⟨u,yes,((J.law q seen (P.valid a row sm)
    (E.member (P.valid b row sm) yes)).mp test).1⟩

theorem separateGap (J : Scale L E A (S K)) (k : M)
    (path : Trace L (S n) C₀ D₀) (a : P.ok (C₀ (num 0)) x)
    (b : P.ok (C₀ (num 0)) y) (t : A.gap (C₀ (num 0)) x y) :
    ApartAt J k D₀ x y := by
  have l := J.forbid (zero_le _)
  rw [Relative.spanZero] at l
  obtain ⟨u,r,d⟩ := A.lowerGap E (path.start.cut l) a b t
  have no := lowerZero J (path.starts (le_refl _)) (E.member a r) b d
  have before := path.forward.before (zero_le _) (zero_le _)
  exact ⟨_,u,zero_le _,E.up a (le_of_lt before) (path.stop.bound (zero_le _)) r,
    path.retain (A := (J.mem (num 0)).deny) (J.forbid (zero_le _)) (E.member a r) b no⟩

theorem separateMiss (J : Scale L E A (S K)) (low : le i k) (ok : le k K)
    (path : Trace L (S (S (S n))) C₀ D₀) (a : P.ok (C₀ (num 0)) x)
    (b : P.ok (C₀ (num 0)) y) (t : miss (J.mem i) C₀ x y) :
    ApartAt J k D₀ x y := by
  obtain ⟨z,u,⟨r,raw₀,hit⟩,denied⟩ := t
  have before := path.forward.before (zero_le _) (zero_le _)
  refine ⟨i,r,low,E.up a (le_of_lt before) (path.stop.bound (zero_le _)) raw₀,?_⟩
  have fresh := E.member a raw₀
  have q := le_trans (le_trans low ok) (le_of_lt (lt_succ_self _))
  apply Classical.byContradiction
  intro no
  obtain ⟨j,F,row,e,pos⟩ :=
    path.openAt (w := (r,y)) (J.mem i) (lt_of_le_of_lt (spanLe q) J.high) ⟨fresh,b⟩ no
  exact J.leftArg q e (e.okAt u row) (e.okAt fresh row) (e.okAt b row)
    (e.shift (A := J.level i) path.start (J.low q) u fresh row hit)
    pos (e.shift (A := (J.mem i).deny) path.start (J.forbid q) u b row denied)

#print axioms separateGap
#print axioms separateMiss
end LTF.TOP3.Command.Age.Matrix