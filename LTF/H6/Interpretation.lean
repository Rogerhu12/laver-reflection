import LTF.H6.Choice

/-! PA formulas for the common-choice reading. Every term may be open.
The arguments of the selector are i, body, environment, name in slots
0, 1, 2, 3. Its interpretation must be identical on both compared lines. -/
namespace LTF.H6.Choice
open Laver.Arith
open LTF.A.Model
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (graphs signAt)
open Names.Code (alt sat_alt domF sat_dom memF sat_mem)
open LaverReflection (T)
open Diagonal (Lookup atom)
open Assignment (Admissible Change)

set_option maxRecDepth 4096
variable {M : Type} [Ops M] {n : Nat}

def chart (w : Form 4) : Choices M :=
  fun i y e x => sat (ext i (ext y (ext e (ext x Fin.elim0)))) w

def chooseF (w : Form 4) (i y e x : Term n) : Form n :=
  w.sub (Fin.cases i (Fin.cases y (Fin.cases e (fun _ => x))))

theorem sat_choose (ρ : Fin n → M) (w : Form 4) (i y e x : Term n) :
    sat ρ (chooseF w i y e x) ↔ chart w (val ρ i) (val ρ y) (val ρ e) (val ρ x) := by
  rw [chooseF,sat_sub,chart]
  apply Iff.of_eq
  apply congrArg (fun a => sat a w)
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  refine Fin.cases ?_ (fun c => ?_) b
  · rfl
  refine Fin.cases ?_ (fun d => ?_) c
  · rfl
  refine Fin.cases ?_ (fun f => Fin.elim0 f) d
  rfl

def lookupF (e i x : Term n) : Form n :=
  .imp (.neg (I.Trial.read e i x))
    (.and (.neg (.ex (I.Trial.read e.lift i.lift (.var 0)))) (.eq x (.num 1)))

def changeF (e i x v : Term n) : Form n :=
  .and (lookupF v i x) (.all (.imp (.neg (.eq (.var 0) i.lift))
    (.all (.imp (lookupF e.lift.lift (.var 1) (.var 0))
      (lookupF v.lift.lift (.var 1) (.var 0))))))

def nextF (e i x v : Term n) : Form n :=
  .and (changeF e i x v) (.all (.imp (.lt (.var 0) v.lift)
    (.neg (changeF e.lift i.lift x.lift (.var 0)))))

def assignedF (h e : Term n) : Form n :=
  .all (.all (.imp (lookupF e.lift.lift (.var 1) (.var 0))
    (domF (.var 0) h.lift.lift)))

def atomT (t : Nat) (i j : Term n) := B.Internal.nodeT t [i,j]
def negativeT (x : Term n) := B.Internal.nodeT 2 [x]

def headF (c : Term n) : Form n :=
  .ex (.ex (alt (.eq c.lift.lift (atomT 0 (.var 1) (.var 0)))
    (alt (.eq c.lift.lift (atomT 1 (.var 1) (.var 0)))
    (alt (.eq c.lift.lift (negativeT (.var 1)))
    (alt (.eq c.lift.lift (atomT 3 (.var 1) (.var 0)))
         (.eq c.lift.lift (atomT 4 (.var 1) (.var 0))))))))

def bitF (s c e : Term n) : Form n := F.Internal.Cells.bit graphs s c e

def compareF (s c e i j x y : Term n) : Form n :=
  .imp (lookupF e i x) (.imp (lookupF e j y)
    (.and (.imp (.eq c (atomT 0 i j)) (.iff (bitF s c e) (.eq x y)))
      (.imp (.eq c (atomT 1 i j)) (.iff (bitF s c e) (memF x y)))))

def atomsF (s c e : Term n) : Form n :=
  .all (.all (.all (.all (compareF s.lift.lift.lift.lift c.lift.lift.lift.lift
    e.lift.lift.lift.lift (.var 3) (.var 2) (.var 1) (.var 0)))))

def childrenF (p s c e x : Term n) : Form n :=
  .and (.imp (.eq c (negativeT x))
    (.and (bitF p x e) (.iff (bitF s c e) (.neg (bitF s x e)))))
    (.all (.imp (.eq c.lift (atomT 3 x.lift (.var 0)))
      (.and (bitF p.lift x.lift e.lift)
        (.and (bitF p.lift (.var 0) e.lift)
          (.iff (bitF s.lift c.lift e.lift)
            (.imp (bitF s.lift x.lift e.lift) (bitF s.lift (.var 0) e.lift)))))))

def connectivesF (p s c e : Term n) : Form n :=
  .all (childrenF p.lift s.lift c.lift e.lift (.var 0))

def witnessF (p s e i y x : Term n) (yes : Bool) : Form n :=
  let child := bitF s.lift y.lift (.var 0)
  .ex (.and (nextF e.lift i.lift x.lift (.var 0))
    (.and (bitF p.lift y.lift (.var 0)) (match yes with | true => child | false => .neg child)))

def answerF (w : Form 4) (h b p s e i y : Term n) : Form n :=
  .all (.imp (alt (.lt (.var 0) b.lift)
    (chooseF w i.lift y.lift e.lift (.var 0)))
    (.imp (domF (.var 0) h.lift)
      (witnessF p.lift s.lift e.lift i.lift y.lift (.var 0) true)))

def counterF (w : Form 4) (h p s e i y : Term n) : Form n :=
  .ex (.and (domF (.var 0) h.lift)
    (.and (chooseF w i.lift y.lift e.lift (.var 0))
      (witnessF p.lift s.lift e.lift i.lift y.lift (.var 0) false)))

def universalF (w : Form 4) (h b p s c e i y : Term n) : Form n :=
  .imp (.eq c (atomT 4 i y)) (.and
    (.imp (bitF s c e) (answerF w h b p s e i y))
    (.imp (.neg (bitF s c e)) (counterF w h p s e i y)))

def bindersF (w : Form 4) (h b p s c e : Term n) : Form n :=
  .all (.all (universalF w h.lift.lift b.lift.lift p.lift.lift s.lift.lift
    c.lift.lift e.lift.lift (.var 1) (.var 0)))

def rowF (w : Form 4) (h b p s c e : Term n) : Form n :=
  .imp (bitF p c e) (.and (headF c) (.and (atomsF s c e)
    (.and (connectivesF p s c e) (bindersF w h b p s c e))))

def maskF (w : Form 4) (h b p s : Term n) : Form n :=
  .all (.all (rowF w h.lift.lift b.lift.lift p.lift.lift s.lift.lift (.var 1) (.var 0)))

def positiveF (w : Form 4) (h c e : Term n) : Form n :=
  .all (.ex (.ex (.and (bitF (.var 1) c.lift.lift.lift e.lift.lift.lift)
    (.and (bitF (.var 0) c.lift.lift.lift e.lift.lift.lift)
      (maskF w h.lift.lift.lift (.var 2) (.var 1) (.var 0))))))

def validF (w : Form 4) (h c : Term n) : Form n :=
  .all (.imp (assignedF h.lift (.var 0)) (positiveF w h.lift c.lift (.var 0)))

def holds (h : T) (w : Form 4) (c : T) : LaverReflection.F :=
  fun n => validF w (h n) (c n)


theorem val_atom (ρ : Fin n → M) (t : Nat) (i j : Term n) :
    val ρ (atomT t i j) = atom t (val ρ i) (val ρ j) := rfl

theorem val_negative (ρ : Fin n → M) (x : Term n) :
    val ρ (negativeT x) = negCode (val ρ x) := rfl

theorem sat_head (ρ : Fin n → M) (c : Term n) :
    sat ρ (headF c) ↔ Constructor (val ρ c) := by
  simp only [headF,sat_ex,sat_alt,sat,val_lift,val_atom,val_negative]
  change (∃ i j, val ρ c = atom 0 i j ∨ val ρ c = atom 1 i j ∨
    val ρ c = negCode i ∨ val ρ c = atom 3 i j ∨ val ρ c = atom 4 i j) ↔ _
  generalize val ρ c = z
  constructor
  · rintro ⟨i,j,h|h|h|h|h⟩
    · rw [h]
      exact .eq _ _
    · rw [h]
      exact .mem _ _
    · rw [h]
      exact .neg _
    · rw [h]
      exact .imp _ _
    · rw [h]
      exact .all _ _
  · intro h
    cases h with
    | eq i j => exact ⟨i,j,.inl rfl⟩
    | mem i j => exact ⟨i,j,.inr (.inl rfl)⟩
    | neg x => exact ⟨x,num 0,.inr (.inr (.inl rfl))⟩
    | imp x y => exact ⟨x,y,.inr (.inr (.inr (.inl rfl)))⟩
    | all i y => exact ⟨i,y,.inr (.inr (.inr (.inr rfl)))⟩

variable [IsPA M]

theorem sat_bitF (ρ : Fin n → M) (s c e : Term n) :
    sat ρ (bitF s c e) ↔ mark (val ρ s) (val ρ c) (val ρ e) :=
  signAt ρ s c e

theorem sat_lookup (ρ : Fin n → M) (e i x : Term n) :
    sat ρ (lookupF e i x) ↔ Lookup (val ρ e) (val ρ i) (val ρ x) := by
  simp only [lookupF,sat,sat_and,sat_ex,sat_read,val_lift]
  <;> rfl

theorem sat_change (ρ : Fin n → M) (e i x v : Term n) :
    sat ρ (changeF e i x v) ↔ Change (val ρ e) (val ρ i) (val ρ x) (val ρ v) := by
  simp only [changeF,sat_and,sat,sat_lookup,val_lift]
  <;> rfl

theorem sat_next (ρ : Fin n → M) (e i x v : Term n) :
    sat ρ (nextF e i x v) ↔ Next (val ρ e) (val ρ i) (val ρ x) (val ρ v) := by
  simp only [nextF,sat_and,sat,sat_change,val_lift]
  <;> rfl

theorem sat_assigned (ρ : Fin n → M) (h e : Term n) :
    sat ρ (assignedF h e) ↔ Admissible (fun x => Names.domain x (val ρ h)) (val ρ e) := by
  simp only [assignedF,sat,sat_lookup,sat_dom,val_lift]
  <;> rfl

theorem sat_atoms (ρ : Fin n → M) (s c e : Term n) :
    sat ρ (atomsF s c e) ↔ Atoms (val ρ s) (val ρ c) (val ρ e) := by
  simp only [atomsF,compareF,sat,sat_and,sat_iff,sat_lookup,sat_bitF,sat_mem,
    val_atom,val_lift]
  <;> rfl

theorem sat_connectives (ρ : Fin n → M) (p s c e : Term n) :
    sat ρ (connectivesF p s c e) ↔
      Connectives (val ρ p) (val ρ s) (val ρ c) (val ρ e) := by
  simp only [connectivesF,childrenF,sat,sat_and,sat_iff,sat_bitF,
    val_negative,val_atom,val_lift]
  <;> rfl

theorem sat_answer (ρ : Fin n → M) (w : Form 4) (h b p s e i y : Term n) :
    sat ρ (answerF w h b p s e i y) ↔
      ∀ x, (lt x (val ρ b) ∨ chart w (val ρ i) (val ρ y) (val ρ e) x) →
        Names.domain x (val ρ h) → ∃ v, Next (val ρ e) (val ρ i) x v ∧
          mark (val ρ p) (val ρ y) v ∧ mark (val ρ s) (val ρ y) v := by
  simp only [answerF,witnessF,sat,sat_ex,sat_and,sat_alt,sat_choose,sat_next,
    sat_dom,sat_bitF,val_lift]
  <;> rfl

theorem sat_counter (ρ : Fin n → M) (w : Form 4) (h p s e i y : Term n) :
    sat ρ (counterF w h p s e i y) ↔
      ∃ x, Names.domain x (val ρ h) ∧ chart w (val ρ i) (val ρ y) (val ρ e) x ∧
        ∃ v, Next (val ρ e) (val ρ i) x v ∧
          mark (val ρ p) (val ρ y) v ∧ ¬ mark (val ρ s) (val ρ y) v := by
  simp only [counterF,witnessF,sat,sat_ex,sat_and,sat_choose,sat_next,
    sat_dom,sat_bitF,val_lift]
  <;> rfl

theorem sat_binders (ρ : Fin n → M) (w : Form 4) (h b p s c e : Term n) :
    sat ρ (bindersF w h b p s c e) ↔ Binders (fun x => Names.domain x (val ρ h))
      (chart w) (val ρ b) (val ρ p) (val ρ s) (val ρ c) (val ρ e) := by
  simp only [bindersF,universalF,sat,sat_and,sat_bitF,sat_answer,sat_counter,
    val_atom,val_lift]
  <;> rfl

theorem sat_mask (ρ : Fin n → M) (w : Form 4) (h b p s : Term n) :
    sat ρ (maskF w h b p s) ↔
      Mask (fun x => Names.domain x (val ρ h)) (chart w) (val ρ b) (val ρ p) (val ρ s) := by
  simp only [maskF,rowF,sat,sat_and,sat_bitF,sat_head,sat_atoms,sat_connectives,
    sat_binders,val_lift]
  <;> rfl

theorem sat_positive (ρ : Fin n → M) (w : Form 4) (h c e : Term n) :
    sat ρ (positiveF w h c e) ↔
      Positive (fun x => Names.domain x (val ρ h)) (chart w) (val ρ c) (val ρ e) := by
  simp only [positiveF,sat,sat_ex,sat_and,sat_bitF,sat_mask,val_lift]
  <;> rfl

theorem sat_valid (ρ : Fin n → M) (w : Form 4) (h c : Term n) :
    sat ρ (validF w h c) ↔ Valid (fun x => Names.domain x (val ρ h)) (chart w) (val ρ c) := by
  simp only [validF,sat,sat_assigned,sat_positive,val_lift]
  <;> rfl

theorem holdsAt (ρ : Fin n → M) (h : T) (w : Form 4) (c : T) :
    sat ρ (holds h w c n) ↔
      Valid (fun x => Names.domain x (val ρ (h n))) (chart w) (val ρ (c n)) :=
  sat_valid ρ w _ _

/-- Arbitrary internal formula codes, in every PA context. -/
theorem mpPA (w : Form 4) (h a c : Term n) :
    Proof [] (.imp (validF w h a)
      (.imp (validF w h (B.Internal.nodeT 3 [a,c])) (validF w h c))) := by
  apply I.consequence
  intro N o pa ρ _
  rw [sat,sat_valid,sat,sat_valid,sat_valid]
  exact fun f g => mp f g

#print axioms holdsAt
#print axioms mpPA
end LTF.H6.Choice
