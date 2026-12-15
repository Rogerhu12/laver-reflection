import LTF.DESCENT.Digits
import LTF.B.Translate

/-! The graph of numerical membership is definable. In particular the
induction leading to the natural-number test does not rely on external
induction over a decoded standard numeral. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES
open LTF.DESCENT.Code
open LTF.DESCENT.Dial (State bind start up)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {n u a b p v : M}
open LTF.B.ArithGraph (InOmega)

theorem memDef : Definable₂ (fun a b => w.mem (w.read a) (w.read b)) := by
  have env (a b : M) : w.mem (w.read a) (w.read b) ↔
      w.holds (member (num 0) (num 1)) (pair a (pair b (num 0))) := by
    rw [w.memAt,w.ofLookup (Assignment.first a _)]
    have h : Diagonal.Lookup (pair a (pair b (num 0))) (num 1) b := by
      rw [numeral 0]
      exact (Assignment.tail a _ (num 0) b).mpr (Assignment.first _ _)
    rw [w.ofLookup h]
  simp only [Definable₂,env]
  apply app₂ w.defined (dt_const _) (dt_pair (dt_var _) (dt_pair (dt_var _) (dt_const _)))

theorem omegaTest (x : X) : InOmega w.mem x ↔
    ∀ s : X, (∀ z, G.EmptyAt w.mem z → w.mem z s) →
      (∀ z, w.mem z s → ∀ v, G.Next w.mem z v → w.mem v s) → w.mem x s := by
  let f := fun (s z : X) => B.Fm.setAt (B.Fm.setAt (fun _ => x) 3 s) 4 z
  change (∀ s : X,
    (∀ z : X, B.Fm.Holds w.mem (f s z) (B.emptyAt 4) → w.mem z s) →
    (∀ z : X, w.mem z s → ∀ v : X,
      B.Fm.Holds w.mem (B.Fm.setAt (f s z) 5 v) (B.succAt 4 5) → w.mem v s) →
    w.mem x s) ↔ _
  simp only [B.holds_emptyAt,B.holds_succAt]
  <;> rfl

namespace NumberOps
variable {w} (k : w.NumberOps)

noncomputable def number (i : M) : X := w.read (Classical.choose (k.total i))

theorem value (h : w.Digit n u) : k.number n = w.read u :=
  w.digitUnique (Classical.choose_spec (k.total n)) h

theorem first : G.EmptyAt w.mem (k.number (num 0)) := by
  obtain ⟨x,hx⟩ := k.zero
  have m := k.initial (u := w.quote x) (by rw [w.read_quote]; exact hx)
  rw [k.value m,w.read_quote]
  exact hx

theorem increase (n : M) : G.Next w.mem (k.number n) (k.number (S n)) := by
  obtain ⟨u,h⟩ := k.total n
  obtain ⟨x,hx⟩ := k.succ (w.read u)
  have m := k.advance h (v := w.quote x) (by rw [w.read_quote]; exact hx)
  rw [k.value m,w.read_quote,k.value h]
  exact hx

theorem containsDef (s : X) : Definable (fun i => w.mem (k.number i) s) := by
  have eq (i : M) : w.mem (k.number i) s ↔
      ∃ u, w.Digit i u ∧ w.mem (w.read u) (w.read (w.quote s)) := by
    rw [w.read_quote]
    constructor
    · obtain ⟨u,h⟩ := k.total i
      rw [k.value h]
      exact fun e => ⟨u,h,e⟩
    rintro ⟨u,h,e⟩
    rw [k.value h]
    exact e
  simp only [Definable,eq]
  apply dp_ex
  apply dp_and
  · apply app₂ w.digitDef <;> apply dt_var
  apply app₂ w.memDef (dt_var _) (dt_const _)

theorem natural (i : M) : InOmega w.mem (k.number i) := by
  rw [w.omegaTest]
  intro s base closed
  exact induction_on i (k.containsDef s) (base _ k.first)
    (fun j h => closed _ h _ (k.increase j))

end NumberOps
end LTF.DESCENT.World
