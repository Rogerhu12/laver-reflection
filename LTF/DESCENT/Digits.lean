import LTF.DESCENT.Numeral
import LTF.DESCENT.BasicZF

/-! A PA-definable graph for sending an arbitrary internal natural
number to the object denoted by the compiled numeral. Extensionality
is used only to identify the empty set and the next set. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES
open LTF.DESCENT.Code
open LTF.DESCENT.Dial (State bind start up)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {n u a b p v : M}

structure NumberOps : Prop where
  ext : ∀ x y, (∀ z, w.mem z x ↔ w.mem z y) → x = y
  zero : ∃ x, G.EmptyAt w.mem x
  succ : ∀ x, ∃ y, G.Next w.mem x y

namespace NumberOps
variable {w} (k : w.NumberOps)
include k

theorem empty {x : X} (h : G.EmptyAt w.mem x) (i : Nat) :
    w.Denotes i (start i) x := by
  intro e
  rw [start,w.standard,B.holds_emptyAt]
  constructor
  · exact fun v => k.ext _ _ fun z => iff_of_false (v z) (h z)
  intro eq
  change G.EmptyAt w.mem (w.value e (num i))
  rw [eq]
  exact h

theorem step {x y : X} (d : G.Next w.mem x y) {i j : Nat} (ne : i ≠ j)
    (h : w.Denotes i a x) : w.Denotes j (up i j a) y := by
  intro e
  rw [Dial.up,w.bindAt]
  have read (z : X) :
      w.holds (num (B.succAt i j).code) (w.put e (num i) z) ↔
        G.Next w.mem z (w.value e (num j)) := by
    rw [w.standard,w.changeAt,B.holds_succAt]
    simp only [B.Fm.setAt,ite_true,Ne.symm ne,ite_false]
    rfl
  constructor
  · rintro ⟨z,hz,s⟩
    have eq := (h _).mp hz
    rw [w.here] at eq
    subst z
    exact k.ext _ _ fun q => ((read _).mp s q).trans (d q).symm
  · intro eq
    refine ⟨x,(h _).mpr (w.here _ _ _),(read x).mpr ?_⟩
    rw [eq]
    exact d

theorem initial (h : G.EmptyAt w.mem (w.read u)) :
    w.Digit (num 0) u :=
  ⟨_,_,Dial.initial,k.empty h 0,k.empty h 1⟩

theorem advance (h : w.Digit n u) (d : G.Next w.mem (w.read u) (w.read v)) :
    w.Digit (S n) v := by
  obtain ⟨a,b,st,h₀,h₁⟩ := h
  exact ⟨_,_,Dial.next st,k.step d (by decide) h₁,k.step d (by decide) h₀⟩

theorem total (n : M) : ∃ u, w.Digit n u := by
  let P := fun i => ∃ u, w.Digit i u
  have d : Definable P := by
    unfold Definable P
    apply dp_ex
    apply app₂ w.digitDef <;> apply dt_var
  apply induction_on n d
  · obtain ⟨x,hx⟩ := k.zero
    exact ⟨w.quote x,k.initial (by rw [w.read_quote]; exact hx)⟩
  rintro i ⟨u,h⟩
  obtain ⟨y,hy⟩ := k.succ (w.read u)
  exact ⟨w.quote y,k.advance h (by rw [w.read_quote]; exact hy)⟩

end NumberOps
end LTF.DESCENT.World

namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}


theorem Slices.arithmetic (a : Slices A L U) : L.NumberOps := by
  constructor
  · rw [a.lower]
    exact fun _ _ h => D.extensional h
  · rw [a.lower]
    exact a.emptyRow
  · rw [a.lower]
    exact fun x => D.insertOne x x

end LTF.DESCENT
