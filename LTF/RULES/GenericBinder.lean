import LTF.RULES.BinderEval

/-! A fixed-binder evaluation over an arbitrary definable terminal
seed. Correctness of the seed is an explicit hypothesis concerning
original leaf signs; it is not a hypothesis that the new filter exists. -/
namespace LTF.RULES.GenericBinder
open Laver.Arith LTF.A.Model LTF.H6
open Choice (chart negCode)
open Tower (names selector)
open BinderEval (Own ownLeaf Reliable)
open DistFresh (Except)
variable {M : Type} [Ops M] [IsPA M]
variable {seed : M → M → Prop}
variable {h i e f c a b k t u : M}

/-- Only actual original leaves need a seed sign guarantee. -/
def Correct (h : M) (seed : M → M → Prop) :=
  ∀ c e, Free.Leaf c → Assignment.Admissible (names h) e →
    (Free.Positive (names h) (chart selector) c e → seed c e) ∧
    (Free.Negative (names h) (chart selector) c e → ¬ seed c e)

def Terminal (seed : M → M → Prop) (i t e c : M) :=
  (Own i c ∧ bit t c) ∨ (¬ Own i c ∧ seed c e)

theorem terminalDefined (defined : Definable₂ seed) :
    Definable₄ (fun i t e c : M => Terminal seed i t e c) := by
  unfold Definable₄ Terminal
  apply dp_or
  · apply dp_and
    · apply app₂ BinderEval.ownDefined <;> apply dt_var
    · apply dp_bit <;> apply dt_var
  · apply dp_and
    · apply dp_not
      apply app₂ BinderEval.ownDefined <;> apply dt_var
    · apply app₂ defined <;> apply dt_var

theorem terminalDef (defined : Definable₂ seed) (i t e : M) :
    Definable (Terminal seed i t e) := by
  unfold Definable
  apply app₄ (terminalDefined defined)
  · apply dt_const
  · apply dt_const
  · apply dt_const
  · apply dt_var

def Eval (seed : M → M → Prop) (i t e c : M) :=
  BooleanValue.Truth (Terminal seed i t e) c

theorem evalDefined (defined : Definable₂ seed) :
    Definable₄ (fun i t e c : M => Eval seed i t e c) := by
  unfold Definable₄ Eval BooleanValue.Truth BooleanValue.Table Free.Laws negCode Diagonal.atom S
  repeat' first
    | apply app₄ (terminalDefined defined)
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

theorem evalKept (low : lt c k)
    (keep : ∀ d, lt d k → (bit t d ↔ bit u d)) :
    Eval seed i t e c ↔ Eval seed i u e c := by
  apply BinderEval.truthCongruent
  intro d small _
  have lower : lt d k := lt_of_le_of_lt (lt_succ.mp small) low
  exact or_congr (and_congr Iff.rfl (keep d lower)) Iff.rfl

theorem evalLeaf (defined : Definable₂ seed) (leaf : Free.Leaf c) :
    Eval seed i t e c ↔ Terminal seed i t e c :=
  BooleanValue.truthLeaf (terminalDef defined i t e) leaf

theorem evalOwn (defined : Definable₂ seed) (own : Own i c) :
    Eval seed i t e c ↔ bit t c := by
  rw [evalLeaf defined (ownLeaf own)]
  simp [Terminal,own]

theorem evalOther (defined : Definable₂ seed)
    (leaf : Free.Leaf c) (other : ¬ Own i c) :
    Eval seed i t e c ↔ seed c e := by
  rw [evalLeaf defined leaf]
  simp [Terminal,other]

theorem evalNeg (defined : Definable₂ seed) (c : M) :
    Eval seed i t e (negCode c) ↔ ¬ Eval seed i t e c :=
  BooleanValue.truthNegative (terminalDef defined i t e) c

theorem evalImp (defined : Definable₂ seed) (a b : M) :
    Eval seed i t e (Diagonal.atom 3 a b) ↔
      (Eval seed i t e a → Eval seed i t e b) :=
  BooleanValue.truthImplication (terminalDef defined i t e) a b

/-- Original signs are read using actual common completions of their
fixed live support. No sign of a Boolean composite is decomposed. -/
theorem sound (defined : Definable₂ seed) (correct : Correct h seed)
    (reliable : Reliable h i e k t) (small : lt c k)
    (same : Except i e f) (admitted : Assignment.Admissible (names h) f) :
    (Free.Positive (names h) (chart selector) c f → Eval seed i t f c) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Eval seed i t f c) := by
  have prepare {p s w : M} (live : Stable.Live (names h) (chart selector) p s)
      (table : BooleanValue.Table (Terminal seed i t f) (S c) w) :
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
      · exact .inr ⟨own,(correct d f leaf admitted).1 yes⟩
    · intro hit trueBit
      have leaf := live.leaf (.inr hit)
      have no := live.negative (Free.byNegative hit)
      rcases (table.2 d low (BooleanValue.leafTerminal leaf)).mp trueBit with
        ⟨own,yes⟩ | ⟨_,yes⟩
      · exact (reliable d f below own same admitted).2 no yes
      · exact (correct d f leaf admitted).2 no yes
  constructor
  · intro positive
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
    obtain ⟨w,table⟩ := BooleanValue.complete (terminalDef defined i t f) (S c)
    exact ⟨w,table,(forced w (prepare live table)).mpr trivial⟩
  · intro negative
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp negative
    rintro ⟨w,table,yes⟩
    exact (forced w (prepare live table)).mp yes

#print axioms evalDefined
#print axioms sound
end LTF.RULES.GenericBinder
