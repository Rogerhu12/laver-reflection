import LTF.TOP3.MatrixBaseTest

/-! Two direct ways to disprove the original successor test.
The distinguishing member is an actual argument of an update. -/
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
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}

open Syntax (peak)
open Names (omega holds succTest containsZero closedSucc naturalBody)
open Env (slots edit)
open Relative (Seen)
variable {w z w' z' : StateAt L (slots p d) K (S (peak d))}
  {g a₀ a₁ i₀ i₁ i₂ i₃ : M}


theorem alongFixed (q : le (add R (S (peak d))) H) (w : StateAt L (slots p d) K (S (peak d)))
    (path : Trace L n w.1.col D) :
    ∃ z, Further R w z ∧ z.1.col = D ∧ z.2 = w.2 ∧ z.1.arg = w.1.arg := by
  obtain ⟨_,y,_,_,dst,_,arg⟩ := path.realize (P := slots p d) w.1.valid
  have e := (Stack.laws K (S (peak d))).1 _ w.2.property
  have k := ((Stack.laws K (S (peak d))).2.2.2.1 _ _ _ w.2.property w.2.property e).1
  refine ⟨(y,w.2),⟨k,?_⟩,dst,rfl,arg⟩
  intro F h
  change F.holds y.arg y.col
  rw [dst,arg]
  exact path.carry F q w.1.valid h

variable (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include book f hi

theorem succTooLarge (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Loaded p w i x) (b' : Loaded p w j y)
    (yes : Positive B v (quant r (succTest i j r)) w)
    (m : Ground w i₀ g)
    (hit : raw (w.1.col (num 0)) u y)
    (am : (J.mem g).deny.holds (u,x) w.1.col)
    (eq : (J.level (S g)).deny.holds (u,x) w.1.col) : False := by
  obtain ⟨v,t,c⟩ := install p w (varLow l) (E.member b'.ok hit)
  have low := subLow l
  unfold succTest at low
  have d₁ := iffLow low
  have d₂ := disjLow d₁.2
  have f₀ := m.stay t.2
  apply f.allHolds hi w (book.leaves p d) l yes t
  apply (f.iffParts hi v low).2.mpr
  refine .inl ⟨book.rawAt f d₁.1 c (b'.stay t jr) (by rwa [← t.1.2.1]),?_⟩
  exact (f.disjoined hi v d₁.2).2.mpr
    ⟨book.denyAt f d₂.1 f₀ c (a.stay t ir) (by rwa [← t.1.2.1]),
      book.rejectAt f d₂.2 f₀ c (a.stay t ir) (by rwa [← t.1.2.1])⟩

theorem succTooSmall (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Loaded p w i x) (b' : Loaded p w j y)
    (yes : Positive B v (quant r (succTest i j r)) w)
    (m : Ground w i₀ g) (e : Index w k)
    (z₀ : P.ok (w.1.col (num 0)) u)
    (hit : (J.mem k).holds (u,x) w.1.col ∨ (J.level (S k)).holds (u,x) w.1.col)
    (no : (J.mem g).deny.holds (u,y) w.1.col) : False := by
  obtain ⟨v,t,c⟩ := install p w (varLow l) z₀
  have low := subLow l
  unfold succTest at low
  have d₁ := iffLow low
  have d₂ := disjLow d₁.2
  have e' : Index v k := by unfold Index; rw [← t.2]; exact e
  apply f.allHolds hi w (book.leaves p d) l yes t
  apply (f.iffParts hi v low).2.mpr
  refine .inr ⟨?_,book.denyAt f d₁.1 (m.stay t.2) c (b'.stay t jr) (by rwa [← t.1.2.1])⟩
  apply (f.disjoined hi v d₁.2).1.mpr
  rcases hit with h|h
  · exact .inl ((book.memHere (w := v) f d₂.1 e' c (a.stay t ir)).mpr (by rwa [← t.1.2.1]))
  exact .inr ((book.eqHere (w := v) f d₂.2 e' c (a.stay t ir)).mpr (by rwa [← t.1.2.1]))

#print axioms succTooLarge
#print axioms succTooSmall
end LTF.TOP3.Command.Age.Matrix
