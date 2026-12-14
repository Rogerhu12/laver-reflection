import LTF.TOP3.MatrixShorthand
import LTF.TOP3.EnvEdit

/-! Variable labels and ages are internal. No representative
of a variable outside the real tape bound is required. -/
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


def Loaded (p : Env.Finite P b) (w : StateAt L (slots p d) K j) (i x : M) :=
  At d b w.1.arg i x

theorem Loaded.ok (a : Loaded p w i x) : P.ok (w.1.col (num 0)) x := by
  have h : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  exact h.ok a

theorem Loaded.unique (a : Loaded p w i x) (t : Loaded p w i y) : x = y := by
  have h : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  exact h.unique a t

theorem readLabel (p : Env.Finite P b) (w : StateAt L (slots p d) K j)
    (l : lt i d) : ∃ x, Loaded p w i x := by
  have h : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  exact h.get l

theorem install (p : Env.Finite P b) (w : StateAt L (slots p d) K j)
    (l : lt i d) (a : P.ok (w.1.col (num 0)) x) :
    ∃ z, Update (edit p d) i w z ∧ Loaded p z i x := by
  have h : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨y,k,t,q⟩ := Env.install p h l a
  let u : Point L (slots p d) := ⟨w.1.col,w.1.time,y,w.1.bound,w.1.src,w.1.front,k⟩
  exact ⟨(u,w.2),⟨⟨rfl,rfl,t⟩,rfl⟩,q⟩

theorem Loaded.stay (a : Loaded p w i x) (h : Update (edit p d) r w z) (ne : i ≠ r) :
    Loaded p z i x := by
  have off : Off d b r w.1.arg z.1.arg := h.1.2.2
  exact (off i ne x).mp a

theorem Loaded.step (a : Loaded p w i x) (s : (Space L (slots p d) K j).Step n w z) :
    Loaded p z i x := by
  have path : Point.Step n w.1 z.1 := s.1
  unfold Loaded
  rw [path.2.1]
  exact a

def Shift (w z : StateAt L P K j) (q : M) :=
  Row T h q ∧ z.1.col (num 0) = T.action q (w.1.col (num 0)) ∧
    z.1.arg = P.push q w.1.arg

theorem Shift.move {P : Slots T h M} {w z : StateAt L P K j}
    (m : (Space L P K j).Move w z) : ∃ q, Shift w z q := by
  obtain ⟨q,r,c,u⟩ := (show Point.Move w.1 z.1 from m.1)
  exact ⟨q,r,by rw [c] <;> rfl,u⟩

theorem Shift.further {P : Slots T h M} {w z : StateAt L P K j}
    (q : le (add R j) H) (l : lt (num 0) (add R j))
    (t : Further R w z) : ∃ i, Shift w z i := by
  have h₀ := w.1.front.cut q
  let test : Prefix P (add R j) :=
    { holds := Span P (add R j) w.1.arg w.1.col
      move := fun _ _ row top v => v.push h₀ w.1.valid row top
      raise := fun _ _ _ eq end₀ v => v.raise eq end₀ }
  have h : Span P (add R j) w.1.arg w.1.col z.1.arg z.1.col := t.2 test (Span.refl h₀ w.1.valid)
  obtain ⟨i,r,e,c,_⟩ := h
  exact ⟨i,r,(c _ l).symm,e.symm⟩

theorem Loaded.shift (a : Loaded p w i x) (t : Shift w z q) :
    Loaded p z i (P.push q x) := by
  have h : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  have top := z.1.front.bound (zero_le _)
  rw [t.2.1] at top
  unfold Loaded
  rw [t.2.2]
  exact Env.moved p h t.1 top a

#print axioms install
#print axioms Loaded.shift
end LTF.TOP3.Command.Age.Matrix