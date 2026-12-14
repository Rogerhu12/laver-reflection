import LTF.TOP3.Command
import LTF.TOP3.WireCheck

/-! Commands on assignments. Failure of the major implication together
with failure of its consequent is not postulated to decide the minor.
The rejection rule is used first on the offending pair and then on
the minor. Exactly these two steps are charged to the MP row. -/

namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}

structure Sign (F : Frame M W) where
  pos : Test F
  neg : Test F
  reject : Reject pos neg

def Valid (D : Test F) (s : M → Sign F) (n c : M) :=
  Closes n (D.both (s c).neg)

def Arrow (A B C : Sign F) := Reject (A.pos.both B.neg) C.pos

/-- Project the rejected body through the actual assignment update.
Its domain test belongs inside the projected command. -/
structure Binder (D : Test F) (A U : Sign F) (counter : Test F) : Prop where
  rejects : Reject counter U.pos
  project : ∀ {n}, Closes n (D.both A.neg) → Closes n (D.both counter)

variable {D : Test F} {s : M → Sign F} {d a b c i n m : M}
  {A B C U : Sign F} {counter : Test F}

theorem Reject.recover {X : Test F} (f : Reject X C.pos)
    (no : Closes n (D.both C.neg)) : Closes (S n) (D.both X) := by
  intro w v g p
  have step : F.Step (add (num 1) n) w v := by rw [numeral 0,succ_add,zero_add]; exact g
  obtain ⟨u,h,k⟩ := F.split step
  have bad := C.reject.now (P := X) f.clash h p.2
  exact no k ⟨D.stable h p.1,bad⟩

theorem Reject.prove {X : Test F} (f : Reject X C.pos)
    (hit : Closes n (D.both X)) : Closes (S n) (D.both C.neg) := by
  intro w v g p
  exact C.reject.clash (f.abstracted hit g p.1) (C.neg.stable g p.2)

theorem Arrow.modus (arr : Arrow A B C)
    (major : Closes n (D.both C.neg))
    (minor : Closes m (D.both A.neg)) :
    Closes (Wire.bill n m) (D.both B.neg) := by
  have denies : Closes (S n) ((D.both B.neg).both A.pos) := by
    intro w z e yes
    exact Reject.recover (C := C) arr major e ⟨yes.1.1,yes.2,yes.1.2⟩
  intro w v g p
  rw [Wire.bill,← succ_add,← succ_add] at g
  obtain ⟨u,l,r⟩ := F.split g
  exact minor r ⟨D.stable l p.1,A.reject.abstracted denies l p⟩

theorem Binder.generalize (h : Binder D A U counter)
    (body : Closes n (D.both A.neg)) : Closes (S n) (D.both U.neg) :=
  Reject.prove (C := U) h.rejects (h.project body)

structure Calculus (d : M) (D : Test F) (s : M → Sign F) : Prop where
  expressed : Definable₂ (Valid D s)
  arrow : ∀ a b, lt (impCode a b) d → Arrow (s a) (s b) (s (impCode a b))
  binder : ∀ i a, lt (allCode i a) d → ∃ u, Binder D (s a) (s (allCode i a)) u

theorem Calculus.rules (f : Calculus d D s) : Wire.Rules d (Valid D s) where
  expressed := f.expressed
  weaken := fun h l => Closes.weaken h l
  mp := fun {n m a c} l h k => (f.arrow a c l).modus h k
  gen := by
    intro n a h i l
    obtain ⟨u,r⟩ := f.binder i a l
    exact r.generalize h

theorem contradiction (f : Calculus d D s) (origins : Wire.Each d (Valid D s))
    (ok : Checked d c) {w v} (path : F.Step n w v)
    (budget : le d n) (env : D w) (no : (s c).neg w) : False :=
  Closes.weaken (Wire.conclude f.rules origins ok) budget path ⟨env,no⟩

#print axioms Arrow.modus
#print axioms Binder.generalize
#print axioms contradiction
end LTF.TOP3.Command
