import LTF.RULES.SelfInner
import LTF.RULES.SelfLogicCode

/-! Arithmetic representation of the inner self-instantiation masks.
Every binder body uses the corrected compatible relation at its own
successor cutoff. The selector and atomic readings are unchanged. -/
namespace LTF.RULES.SelfInner
open Laver.Arith
open LTF.A.Model LTF.H6
open Free (Laws Leaf Asserts Atoms)
open Choice (chart bitF sat_bitF atomT negativeT val_atom val_negative
  lookupF sat_lookup nextF sat_next chooseF sat_choose assignedF sat_assigned)
open Names.Code (alt sat_alt digit sat_digit domF sat_dom memF sat_mem)
open LaverReflection (T)
variable {M : Type} [Ops M] {n : Nat}

def lawF (t c a : Term n) : Form n :=
  .and (.imp (.eq c (negativeT a)) (.iff (digit t c) (.neg (digit t a))))
    (.all (.imp (.eq c.lift (atomT 3 a.lift (.var 0)))
      (.iff (digit t.lift c.lift)
        (.imp (digit t.lift a.lift) (digit t.lift (.var 0))))))

def lawsF (k t : Term n) : Form n :=
  .all (.imp (.lt (.var 0) k.lift)
    (.all (lawF t.lift.lift (.var 1) (.var 0))))

def assertsF (p s c e : Term n) (r : Form n) : Form n :=
  .and (.imp (bitF p c e) r) (.imp (bitF s c e) (.neg r))

def compatibleF (p s k e t : Term n) : Form n :=
  .and (.and (lawsF k t) (.all (.imp (.lt (.var 0) k.lift)
    (assertsF p.lift s.lift (.var 0) e.lift (digit t.lift (.var 0))))))
    (SelfLogic.lawF k t)

def forcesF (p s c e : Term n) (yes : Bool) : Form n :=
  let claim := digit (.var 0) c.lift
  .all (.imp (compatibleF p.lift s.lift (Laver.Arith.next c.lift) e.lift (.var 0))
    (if yes then claim else .neg claim))

def leafF (c : Term n) : Form n :=
  .ex (.ex (alt (.eq c.lift.lift (atomT 0 (.var 1) (.var 0)))
    (alt (.eq c.lift.lift (atomT 1 (.var 1) (.var 0)))
      (.eq c.lift.lift (atomT 4 (.var 1) (.var 0))))))

def compareF (p s c e i j x y : Term n) : Form n :=
  .imp (lookupF e i x) (.imp (lookupF e j y)
    (.and (.imp (.eq c (atomT 0 i j)) (assertsF p s c e (.eq x y)))
      (.imp (.eq c (atomT 1 i j)) (assertsF p s c e (memF x y)))))

def atomsF (p s c e : Term n) : Form n :=
  .all (.all (.all (.all (compareF p.lift.lift.lift.lift s.lift.lift.lift.lift
    c.lift.lift.lift.lift e.lift.lift.lift.lift (.var 3) (.var 2) (.var 1) (.var 0)))))

def witnessF (p s e i y x : Term n) (yes : Bool) : Form n :=
  .ex (.and (nextF e.lift i.lift x.lift (.var 0))
    (forcesF p.lift s.lift y.lift (.var 0) yes))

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
    (.imp (bitF p c e) (answerF w h b p s e i y))
    (.imp (bitF s c e) (counterF w h p s e i y)))

def bindersF (w : Form 4) (h b p s c e : Term n) : Form n :=
  .all (.all (universalF w h.lift.lift b.lift.lift p.lift.lift s.lift.lift
    c.lift.lift e.lift.lift (.var 1) (.var 0)))

def rowF (w : Form 4) (h b p s c e : Term n) : Form n :=
  .imp (alt (bitF p c e) (bitF s c e))
    (.and (leafF c) (.and (atomsF p s c e) (bindersF w h b p s c e)))

def maskF (w : Form 4) (h b p s : Term n) : Form n :=
  .all (.all (rowF w h.lift.lift b.lift.lift p.lift.lift s.lift.lift (.var 1) (.var 0)))

def signedF (w : Form 4) (h c e : Term n) (yes : Bool) : Form n :=
  .all (.ex (.ex (.and (maskF w h.lift.lift.lift (.var 2) (.var 1) (.var 0))
    (forcesF (.var 1) (.var 0) c.lift.lift.lift e.lift.lift.lift yes))))

def positiveF (w : Form 4) (h c e : Term n) : Form n := signedF w h c e true
def negF (w : Form 4) (h c e : Term n) : Form n := signedF w h c e false

def validF (w : Form 4) (h c : Term n) : Form n :=
  .all (.imp (assignedF h.lift (.var 0)) (positiveF w h.lift c.lift (.var 0)))

def holds (h : T) (w : Form 4) (c : T) : LaverReflection.F :=
  fun n => validF w (h n) (c n)

theorem sat_laws (ρ : Fin n → M) (k t : Term n) :
    sat ρ (lawsF k t) ↔ Laws (val ρ k) (val ρ t) := by
  simp only [lawsF,lawF,sat_and,sat_iff,sat,sat_digit,val_lift,val_atom,val_negative]
  <;> rfl

theorem sat_leaf (ρ : Fin n → M) (c : Term n) :
    sat ρ (leafF c) ↔ Leaf (val ρ c) := by
  simp only [leafF,sat_ex,sat_alt,sat,val_lift,val_atom]
  <;> rfl

variable [IsPA M]

theorem sat_asserts (ρ : Fin n → M) (p s c e : Term n) (r : Form n) :
    sat ρ (assertsF p s c e r) ↔
      Asserts (val ρ p) (val ρ s) (val ρ c) (val ρ e) (sat ρ r) := by
  simp only [assertsF,sat_and,sat,sat_bitF]
  <;> rfl

theorem sat_compatible (ρ : Fin n → M) (p s k e t : Term n) :
    sat ρ (compatibleF p s k e t) ↔
      Compatible (val ρ p) (val ρ s) (val ρ k) (val ρ e) (val ρ t) := by
  simp only [compatibleF,sat_and,sat,sat_laws,sat_asserts,sat_digit,SelfLogic.sat_law,val_lift]
  <;> rfl

theorem sat_forcesTrue (ρ : Fin n → M) (p s c e : Term n) :
    sat ρ (forcesF p s c e true) ↔ Forces (val ρ p) (val ρ s) (val ρ c) (val ρ e) True := by
  simp only [forcesF,↓reduceIte,sat,sat_compatible,sat_digit,Laver.Arith.next,
    val,val_lift,Forces,iff_true]
  <;> rfl

theorem sat_forcesFalse (ρ : Fin n → M) (p s c e : Term n) :
    sat ρ (forcesF p s c e false) ↔ Forces (val ρ p) (val ρ s) (val ρ c) (val ρ e) False := by
  simp only [forcesF,Bool.false_eq_true,↓reduceIte,sat,sat_compatible,sat_digit,
    Laver.Arith.next,val,val_lift,Forces,iff_false]
  <;> rfl

theorem sat_forces (ρ : Fin n → M) (p s c e : Term n) (yes : Bool) :
    sat ρ (forcesF p s c e yes) ↔
      Forces (val ρ p) (val ρ s) (val ρ c) (val ρ e) (yes = true) := by
  cases yes
  · simp only [Bool.false_eq_true,sat_forcesFalse]
  · simp only [eq_self,sat_forcesTrue]

theorem sat_atoms (ρ : Fin n → M) (p s c e : Term n) :
    sat ρ (atomsF p s c e) ↔ Atoms (val ρ p) (val ρ s) (val ρ c) (val ρ e) := by
  simp only [atomsF,compareF,sat,sat_and,sat_lookup,sat_asserts,sat_mem,val_atom,val_lift]
  <;> rfl

theorem sat_binders (ρ : Fin n → M) (w : Form 4) (h b p s c e : Term n) :
    sat ρ (bindersF w h b p s c e) ↔
      Binders (fun x => Names.domain x (val ρ h)) (chart w) (val ρ b) (val ρ p) (val ρ s)
        (val ρ c) (val ρ e) := by
  simp only [bindersF,universalF,answerF,counterF,witnessF,sat,sat_and,sat_ex,
    sat_alt,sat_choose,sat_next,sat_dom,sat_bitF,sat_forcesTrue,sat_forcesFalse,
    val_atom,val_lift]
  <;> rfl

theorem sat_mask (ρ : Fin n → M) (w : Form 4) (h b p s : Term n) :
    sat ρ (maskF w h b p s) ↔
      Mask (fun x => Names.domain x (val ρ h)) (chart w) (val ρ b) (val ρ p) (val ρ s) := by
  simp only [maskF,rowF,sat,sat_and,sat_alt,sat_bitF,sat_leaf,sat_atoms,sat_binders,val_lift]
  <;> rfl

theorem sat_positive (ρ : Fin n → M) (w : Form 4) (h c e : Term n) :
    sat ρ (positiveF w h c e) ↔
      Positive (fun x => Names.domain x (val ρ h)) (chart w) (val ρ c) (val ρ e) := by
  simp only [positiveF,signedF,sat,sat_ex,sat_and,sat_forcesTrue,sat_mask,val_lift]
  <;> rfl

theorem sat_neg (ρ : Fin n → M) (w : Form 4) (h c e : Term n) :
    sat ρ (negF w h c e) ↔
      Negative (fun x => Names.domain x (val ρ h)) (chart w) (val ρ c) (val ρ e) := by
  simp only [negF,signedF,sat,sat_ex,sat_and,sat_forcesFalse,sat_mask,val_lift]
  <;> rfl

theorem sat_valid (ρ : Fin n → M) (w : Form 4) (h c : Term n) :
    sat ρ (validF w h c) ↔ Valid (fun x => Names.domain x (val ρ h)) (chart w) (val ρ c) := by
  simp only [validF,sat,sat_assigned,sat_positive,val_lift]
  <;> rfl

theorem holdsAt (ρ : Fin n → M) (h : T) (w : Form 4) (c : T) :
    sat ρ (holds h w c n) ↔
      Valid (fun x => Names.domain x (val ρ (h n))) (chart w) (val ρ (c n)) :=
  sat_valid ρ w _ _

def liveF (w : Form 4) (h p s : Term n) : Form n :=
  .all (.ex (.ex (.and
    (maskF w h.lift.lift.lift (.var 2) (.var 1) (.var 0))
    (Stable.includesF p.lift.lift.lift s.lift.lift.lift (.var 1) (.var 0)))))

theorem sat_live (ρ : Fin n → M) (w : Form 4) (h p s : Term n) :
    sat ρ (liveF w h p s) ↔
      Live (Tower.names (val ρ h)) (chart w) (val ρ p) (val ρ s) := by
  simp only [liveF,sat,sat_ex,sat_and,sat_mask,Stable.satIncludes,val_lift,val,Live] <;> rfl

theorem originalPA (w : Form 4) (h c e : Term n) :
    Proof [] (.imp (Free.positiveF w h c e) (positiveF w h c e)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Free.sat_positive,sat_positive]
  exact fromPositive

theorem selfInstPA (w : Form 4) (h i a : Term n) :
    Proof [] (validF w h (atomT 3 (atomT 4 i a) a)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_valid,val_atom,val_atom]
  exact selfInstValid (val ρ i) (val ρ a)

#print axioms sat_live
#print axioms originalPA
#print axioms selfInstPA
#print axioms sat_forces
#print axioms sat_mask
#print axioms holdsAt
end LTF.RULES.SelfInner
