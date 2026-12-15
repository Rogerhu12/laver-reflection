import LTF.RULES.OldKeyReading
import LTF.RULES.DistAgreement
import LTF.RULES.DistCode
import LTF.RULES.LiveExtract

/-! A single binder is evaluated against one common prefix. Its own
universal leaves read that prefix; all other terminals use the actual
global original-Free value-key reading. Malformed leaves retain the old local
positive predicate solely to preserve arbitrary original supports. -/
namespace LTF.RULES.BinderEval
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open DistFresh (Except)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f g z c a k t u : M}

def Seed (h c e : M) :=
  (WF c ∧ OldKeyReading.Read h c e) ∨
    (¬ WF c ∧ Free.Positive (names h) (chart selector) c e)

theorem seedDefined (h : M) : Definable₂ (Seed h) := by
  unfold Definable₂ Seed
  apply dp_or
  · apply dp_and
    · apply app₁ NormImages.wfDefined
      apply dt_var
    · apply app₂ (OldKeyReading.defined h) <;> apply dt_var
  · apply dp_and
    · apply dp_not
      apply app₁ NormImages.wfDefined
      apply dt_var
    · apply DistCode.positiveDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var

theorem seedPositive (admitted : Assignment.Admissible (names h) e)
    (yes : Free.Positive (names h) (chart selector) c e) : Seed h c e := by
  by_cases wf : WF c
  · exact .inl ⟨wf,OldKeyReading.oldPositive wf admitted yes⟩
  · exact .inr ⟨wf,yes⟩

theorem seedNegative (admitted : Assignment.Admissible (names h) e)
    (no : Free.Negative (names h) (chart selector) c e) : ¬ Seed h c e := by
  rintro (⟨wf,yes⟩ | ⟨_,yes⟩)
  · exact OldKeyReading.oldNegative wf admitted no yes
  · exact Free.exclude yes no

theorem seedFresh (wf : WF c) (absent : Absent i c)
    (step : Assignment.Change e i z f) : Seed h c e ↔ Seed h c f := by
  have left : Seed h c e ↔ OldKeyReading.Read h c e := by simp [Seed,wf]
  have right : Seed h c f ↔ OldKeyReading.Read h c f := by simp [Seed,wf]
  exact left.trans ((OldKeyReading.fresh wf absent step).trans right.symm)

def Own (i c : M) := ∃ a, c = atom 4 i a

theorem ownDefined : Definable₂ (Own (M := M)) := by
  unfold Definable₂ Own Diagonal.atom pair S
  definable

theorem ownLeaf (own : Own i c) : Free.Leaf c := by
  obtain ⟨a,rfl⟩ := own
  exact ⟨i,a,.inr (.inr rfl)⟩

def TerminalReading (h i t e c : M) :=
  (Own i c ∧ bit t c) ∨ (¬ Own i c ∧ Seed h c e)

theorem terminalDefined (h : M) :
    Definable₄ (fun i t e c : M => TerminalReading h i t e c) := by
  unfold Definable₄ TerminalReading
  apply dp_or
  · apply dp_and
    · apply app₂ ownDefined <;> apply dt_var
    · apply dp_bit <;> apply dt_var
  · apply dp_and
    · apply dp_not
      apply app₂ ownDefined <;> apply dt_var
    · apply app₂ (seedDefined h) <;> apply dt_var

theorem terminalDef (h i t e : M) : Definable (TerminalReading h i t e) := by
  unfold Definable
  apply app₄ (terminalDefined h)
  · apply dt_const
  · apply dt_const
  · apply dt_const
  · apply dt_var

def Eval (h i t e c : M) := BooleanValue.Truth (TerminalReading h i t e) c

theorem evalDefined (h : M) :
    Definable₄ (fun i t e c : M => Eval h i t e c) := by
  unfold Definable₄ Eval BooleanValue.Truth BooleanValue.Table Free.Laws negCode atom S
  repeat' first
    | apply app₄ (terminalDefined h)
    | apply app₁ BooleanValue.terminalDef
    | apply dp_bit
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem truthCongruent {P Q : M → Prop}
    (same : ∀ d, lt d (S c) → BooleanValue.Terminal d → (P d ↔ Q d)) :
    BooleanValue.Truth P c ↔ BooleanValue.Truth Q c := by
  constructor
  · rintro ⟨v,table,yes⟩
    exact ⟨v,⟨table.1,fun d low leaf => (table.2 d low leaf).trans (same d low leaf)⟩,yes⟩
  · rintro ⟨v,table,yes⟩
    exact ⟨v,⟨table.1,fun d low leaf => (table.2 d low leaf).trans (same d low leaf).symm⟩,yes⟩

theorem evalKept (low : lt c k)
    (keep : ∀ d, lt d k → (bit t d ↔ bit u d)) :
    Eval h i t e c ↔ Eval h i u e c := by
  apply truthCongruent
  intro d small _
  have lower : lt d k := lt_of_le_of_lt (lt_succ.mp small) low
  exact or_congr (and_congr Iff.rfl (keep d lower)) Iff.rfl

theorem evalLeaf (leaf : Free.Leaf c) :
    Eval h i t e c ↔ TerminalReading h i t e c :=
  BooleanValue.truthLeaf (terminalDef h i t e) leaf

theorem evalOwn (own : Own i c) : Eval h i t e c ↔ bit t c := by
  rw [evalLeaf (ownLeaf own)]
  simp [TerminalReading,own]

theorem evalOther (leaf : Free.Leaf c) (other : ¬ Own i c) :
    Eval h i t e c ↔ Seed h c e := by
  rw [evalLeaf leaf]
  simp [TerminalReading,other]

theorem evalNeg (c : M) :
    Eval h i t e (negCode c) ↔ ¬ Eval h i t e c :=
  BooleanValue.truthNegative (terminalDef h i t e) c

theorem evalImp (a b : M) :
    Eval h i t e (atom 3 a b) ↔ (Eval h i t e a → Eval h i t e b) :=
  BooleanValue.truthImplication (terminalDef h i t e) a b

theorem exceptRefl (i e : M) : Except i e e := fun _ _ _ => Iff.rfl

theorem exceptOfChange (step : Assignment.Change e i z f) : Except i e f :=
  fun j ne y => (SubstitutionEnv.away step ne).symm

theorem rebase (same : Except i e f) (step : Assignment.Change e i z g) :
    Assignment.Change f i z g :=
  ⟨step.1,fun j ne y hit => step.2 j ne y ((same j ne y).mpr hit)⟩

def Reliable (h i e k t : M) :=
  ∀ c f, lt c k → Own i c → Except i e f →
    Assignment.Admissible (names h) f →
    (Free.Positive (names h) (chart selector) c f → bit t c) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ bit t c)

theorem reliableDefined (h i e : M) : Definable₂ (fun k t => Reliable h i e k t) := by
  unfold Definable₂ Reliable DistFresh.Except
  repeat' first
    | apply app₂ ownDefined
    | apply SelfInner.admittedDef
    | apply DistCode.positiveDef selector
    | apply DistCode.negativeDef selector
    | apply Assignment.dpLookup
    | apply dp_bit
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem sound (reliable : Reliable h i e k t) (small : lt c k)
    (same : Except i e f) (admitted : Assignment.Admissible (names h) f) :
    (Free.Positive (names h) (chart selector) c f → Eval h i t f c) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Eval h i t f c) := by
  have prepare {p s : M} (live : Stable.Live (names h) (chart selector) p s)
      {w : M} (table : BooleanValue.Table (TerminalReading h i t f) (S c) w) :
      Free.Compatible p s (S c) f w := by
    refine ⟨table.1,?_⟩
    intro d low
    have below : lt d k := lt_of_le_of_lt (lt_succ.mp low) small
    constructor
    · intro hit
      have leaf := live.leaf (.inl hit)
      have yes := live.positive (Free.byPositive hit)
      apply (table.2 d low (BooleanValue.leafTerminal leaf)).mpr
      by_cases own : Own i d
      · exact .inl ⟨own,(reliable d f below own same admitted).1 yes⟩
      · exact .inr ⟨own,seedPositive admitted yes⟩
    · intro hit trueBit
      have leaf := live.leaf (.inr hit)
      have no := live.negative (Free.byNegative hit)
      have selected := (table.2 d low (BooleanValue.leafTerminal leaf)).mp trueBit
      rcases selected with ⟨own,yes⟩ | ⟨_,yes⟩
      · exact (reliable d f below own same admitted).2 no yes
      · exact seedNegative admitted no yes
  constructor
  · intro positive
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
    obtain ⟨w,table⟩ := BooleanValue.complete (terminalDef h i t f) (S c)
    exact ⟨w,table,(forced w (prepare live table)).mpr trivial⟩
  · intro negative
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp negative
    rintro ⟨w,table,yes⟩
    exact (forced w (prepare live table)).mp yes

#print axioms seedPositive
#print axioms evalDefined
#print axioms sound
end LTF.RULES.BinderEval
