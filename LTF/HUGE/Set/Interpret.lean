import LTF.HUGE.Set.Ground

/-! A compositional reading of the literal arithmetic templates.
At a binder the body is determined by the code, independently of
the value assigned to the new variable. No computation of the large
numerals of the complete formula is required. -/
namespace LTF.HUGE.Standard.Template
open LaverReflection
open LTF.EXPORT.SchemeCode (read)
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop} {s : Nat → X} {i a b c d e f : T}
variable {x y z u v w : X} {P Q : Prop} {p q : Z}

def ix (t : T) := read (t 0)
def put (s : Nat → X) (i : T) (x : X) := setAt s (ix i) x
def Slot (i : T) (s : Nat → X) (a : T) (x : X) :=
  ix a < ix i ∧ s (ix a) = x

theorem Slot.top : Slot (inc i) (put s i x) i x :=
  ⟨Nat.lt_succ_self _,by simp [put,setAt]⟩

theorem Slot.wk (h : Slot i s a x) {y : X} : Slot (inc i) (put s i y) a x := by
  refine ⟨Nat.lt_succ_of_lt h.1,?_⟩
  rw [put,setAt,ite_eq_right (Nat.ne_of_lt h.1)]
  exact h.2

def View (r : X → X → Prop) (i : T) (s : Nat → X) (p : Z) (P : Prop) :=
  ∃ A : Fm, A.code = ix (p i) ∧ (Holds r s A ↔ P)

namespace View
theorem atForm (h : View r i s p P) {A : Fm} (c : A.code = ix (p i)) :
    Holds r s A ↔ P := by
  obtain ⟨B,g,k⟩ := h
  rw [Fm.code_inj.mp (c.trans g.symm)]
  exact k

theorem changeProp (h : View r i s p P) (k : P ↔ Q) : View r i s p Q := by
  obtain ⟨A,c,w⟩ := h
  exact ⟨A,c,w.trans k⟩

theorem eq (u : Slot i s a x) (v : Slot i s b y) :
    View r i s (eqZ a b) (x = y) := by
  refine ⟨.eq (ix a) (ix b),rfl,?_⟩
  rw [Holds,u.2,v.2]

theorem mem (u : Slot i s a x) (v : Slot i s b y) :
    View r i s (memZ a b) (r x y) := by
  refine ⟨.mem (ix a) (ix b),rfl,?_⟩
  rw [Holds,u.2,v.2]

theorem neg (h : View r i s p P) : View r i s (notZ p) (¬ P) := by
  obtain ⟨A,c,k⟩ := h
  exact ⟨.neg A,by rw [Fm.code,c]; rfl,not_congr k⟩

theorem imp (h : View r i s p P) (g : View r i s q Q) :
    View r i s (joinZ impS p q) (P → Q) := by
  obtain ⟨A,c,k⟩ := h
  obtain ⟨B,d,l⟩ := g
  exact ⟨.imp A B,by rw [Fm.code,c,d]; rfl,imp_congr k l⟩

theorem both (h : View r i s p P) (g : View r i s q Q) :
    View r i s (joinZ andS p q) (P ∧ Q) :=
  (h.imp g.neg).neg.changeProp (by grind)

theorem either (h : View r i s p P) (g : View r i s q Q) :
    View r i s (joinZ orS p q) (P ∨ Q) :=
  (h.neg.imp g).changeProp (by grind)

theorem iff (h : View r i s p P) (g : View r i s q Q) :
    View r i s (joinZ iffS p q) (P ↔ Q) :=
  ((h.imp g).both (g.imp h)).changeProp ⟨fun k => ⟨k.1,k.2⟩,fun k => ⟨k.mp,k.mpr⟩⟩

theorem all {t : T → Z} {R : X → Prop}
    (h : ∀ z, View r (inc i) (put s i z) (t i) (R z)) :
    View r i s (allZ t) (∀ z, R z) := by
  obtain ⟨A,c,_⟩ := h (s 0)
  refine ⟨.all (ix i) A,by rw [Fm.code,c]; rfl,?_⟩
  rw [Holds]
  exact forall_congr' fun z => (h z).atForm c

theorem ex {t : T → Z} {R : X → Prop}
    (h : ∀ z, View r (inc i) (put s i z) (t i) (R z)) :
    View r i s (exZ t) (∃ z, R z) :=
  (all (t := fun a => notZ (t a)) (R := fun z => ¬ R z)
    (fun z => (h z).neg)).neg.changeProp (by grind)

#print axioms all
end View
end LTF.HUGE.Standard.Template
