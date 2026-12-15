import LTF.HUGE.Natural

/-! Positive checks lift along the numeral map. The source witnesses
are mapped individually into the PA model. In particular the proof of
a separation or replacement instance must retain its closure rows. -/
namespace LTF.HUGE.Finite
open LTF.A.Model
open LTF.B.FromTape.Source
open Rows
variable {M : Type} [Ops M]

def Maps (P : Nat → Prop) (Q : M → Prop) := ∀ x, P x → Q (num x)
structure Sends (p q : Prop) : Prop where
  send : p → q

private theorem disjunction {p q r s : Prop} (a : Sends p r) (b : Sends q s) :
    Sends (p ∨ q) (r ∨ s) := ⟨fun h => h.imp a.send b.send⟩

private theorem conjunction {p q r s : Prop} (a : Sends p r) (b : Sends q s) :
    Sends (p ∧ q) (r ∧ s) := ⟨fun h => ⟨a.send h.1,b.send h.2⟩⟩

private theorem existential {p : Nat → Prop} {q : M → Prop}
    (g : ∀ x, Sends (p x) (q (num x))) : Sends (∃ x, p x) (∃ y, q y) :=
  ⟨fun ⟨x,h⟩ => ⟨num x,(g x).send h⟩⟩

private theorem positive {a b : Nat} {x y : M} (l : num a = x) (r : num b = y) :
    Sends (a = b) (x = y) := ⟨fun h => l.symm.trans ((congrArg num h).trans r)⟩

variable {P : Nat → Prop} {Q : M → Prop}

private theorem citation (h : Maps P Q) {a : Nat} {b : M} (eq : num a = b) :
    Sends (P a) (Q b) := ⟨fun g => eq ▸ h a g⟩

variable [IsPA M]

private theorem unequal {a b : Nat} {x y : M} (l : num a = x) (r : num b = y) :
    Sends (a ≠ b) (x ≠ y) :=
  ⟨fun h e => h (num_inj.mp (l.trans (e.trans r.symm)))⟩

private theorem smaller {a b : Nat} {x y : M} (l : num a = x) (r : num b = y) :
    Sends (lt a b) (lt x y) := by
  subst x y
  exact ⟨num_lt.mpr⟩

private theorem fixedLift (q : Nat) : Sends (Fixed q) (Fixed (num q : M)) := by
  constructor
  rintro ⟨t,ht,rfl⟩
  exact ⟨t,ht,closedLift _⟩

private theorem separationLift (h p : Nat) :
    (num (separation h p) : M) = separation (num h) (num p) := by
  simp only [separation,iffS,exS,andS,allS,member,negS,impS,packLift,
    List.map_cons,List.map_nil,succLift,plusLift] <;> rfl

private theorem replacementLift (h p : Nat) :
    (num (replacement h p) : M) = replacement (num h) (num p) := by
  simp only [replacement,iffS,exS,andS,allS,member,equal,negS,impS,packLift,
    List.map_cons,List.map_nil,succLift,plusLift] <;> rfl

private theorem zeroLift (x : Nat) :
    (num (emptyAt x) : M) = emptyAt (num x) := by
  simp only [emptyAt,allS,member,negS,packLift,List.map_cons,List.map_nil] <;> rfl

private theorem nextLift (y x : Nat) :
    (num (succAt y x) : M) = succAt (num y) (num x) := by
  simp only [succAt,iffS,orS,andS,allS,equal,member,negS,impS,packLift,List.map_cons,List.map_nil] <;> rfl

private theorem pairLogical (x y : Nat) :
    (num (andS x y) : M) = andS (num x) (num y) := by
  simp only [andS,negS,impS,packLift,List.map_cons,List.map_nil] <;> rfl

private theorem existentialLogical (x y : Nat) :
    (num (exS x y) : M) = exS (num x) (num y) := by
  simp only [exS,negS,allS,packLift,List.map_cons,List.map_nil] <;> rfl

local macro "moveChecks " h:ident : tactic =>
  `(tactic|
    (repeat' first
      | apply disjunction | apply conjunction | (apply existential; intro)
      | apply citation $h | apply positive | apply unequal | apply smaller
     all_goals
       first | rfl | (simp only [separationLift,replacementLift,zeroLift,nextLift,pairLogical,existentialLogical,
         negS,allS,impS,equal,member,packLift,List.map_cons,List.map_nil,
         succLift,plusLift] <;> rfl)))

private theorem wfLift (h : Maps P Q) (p a : Nat) :
    Sends (WF (refs P) p a) (WF (refs Q) (num p) (num a)) := by
  unfold WF IsAtom refs
  moveChecks h

private theorem absentLift (h : Maps P Q) (p x : Nat) :
    Sends (Absent (refs P) p x) (Absent (refs Q) (num p) (num x)) := by
  unfold Absent IsAtom refs
  moveChecks h

private theorem replaceLift (h : Maps P Q) (p x y q : Nat) :
    Sends (Replace (refs P) p x y q) (Replace (refs Q) (num p) (num x) (num y) (num q)) := by
  unfold Replace Change refs
  moveChecks h

private theorem closureLift (h : Maps P Q) (p a q : Nat) :
    Sends (Closure (refs P) p a q) (Closure (refs Q) (num p) (num a) (num q)) := by
  unfold Closure refs
  moveChecks h

private theorem numeralLift (h : Maps P Q) (m x p : Nat) :
    Sends (Numeral (refs P) m x p) (Numeral (refs Q) (num m) (num x) (num p)) := by
  unfold Numeral refs
  moveChecks h

private theorem logicalLift (h : Maps P Q) (p : Nat) :
    Sends (Logical (refs P) p) (Logical (refs Q) (num p)) := by
  unfold Logical refs
  moveChecks h

private theorem zfLift (h : Maps P Q) (p : Nat) :
    Sends (ZF (refs P) p) (ZF (refs Q) (num p)) := by
  unfold ZF
  apply disjunction (fixedLift p)
  unfold refs
  moveChecks h

private theorem initialLift (h : Maps P Q) (r : Nat) :
    Sends (initial (refs P) r) (initial (refs Q) (num r)) := by
  unfold initial
  repeat' first
    | apply wfLift h | apply absentLift h | apply replaceLift h | apply closureLift h
    | apply numeralLift h | apply disjunction | apply conjunction | (apply existential; intro)
    | apply positive
  all_goals first | rfl | (simp only [packLift,List.map_cons,List.map_nil] <;> rfl)

omit [IsPA M] in
private theorem noScheme (p : Nat) :
    Sends (ax plain (refs P) p) (ax plain (refs Q) (num p)) :=
  ⟨fun ⟨_,_,f,_⟩ => False.elim f⟩

private theorem inferenceLift (h : Maps P Q) (p : Nat) :
    Sends (inference plain (refs P) p) (inference plain (refs Q) (num p)) := by
  unfold inference
  repeat' first
    | apply logicalLift h | apply zfLift h | apply noScheme | apply disjunction
    | apply conjunction | (apply existential; intro)
  all_goals
    try unfold refs
    moveChecks h

theorem rowLift (h : Maps P Q) (r : Nat) : Sends (row plain P r) (row plain Q (num r)) := by
  unfold row
  apply disjunction (initialLift h r)
  apply disjunction
  · apply existential
    intro p
    refine conjunction ?_ (inferenceLift h p)
    moveChecks h
  apply conjunction
  · apply positive rfl
    rw [packLift,List.map_cons,List.map_nil,acLift]
  apply existential
  intro n
  unfold refs
  apply citation h
  rw [packLift,List.map_cons,List.map_cons,List.map_nil,acLift]

#print axioms rowLift
end LTF.HUGE.Finite
