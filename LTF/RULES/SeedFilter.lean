import LTF.RULES.GenericBinder

/-! Prefix construction for a fixed binder after changing the terminal
seed. The table is built by internal PA induction. Its original-sign
reliability is proved at each newly added universal, using the actual
smaller body and admissible assignment updates. -/
namespace LTF.RULES.SeedFilter
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open DistFresh (Except)
open BinderEval (Own Reliable exceptRefl)
open GenericBinder (Correct Terminal Eval)
variable {M : Type} [Ops M] [IsPA M]
variable {seed : M → M → Prop}
variable {h i e f a c k t u : M}

def AllBody (seed : M → M → Prop) (h i e t a : M) :=
  ∀ f, Except i e f → Assignment.Admissible (names h) f → Eval seed i t f a

theorem allBodyDefined (defined : Definable₂ seed) (h i e : M) :
    Definable₂ (fun t a => AllBody seed h i e t a) := by
  unfold Definable₂ AllBody DistFresh.Except
  repeat' first
    | apply app₄ (GenericBinder.evalDefined defined)
    | apply SelfInner.admittedDef
    | apply Assignment.dpLookup
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

theorem allBodyKept (low : lt a k)
    (keep : ∀ d, lt d k → (bit t d ↔ bit u d)) :
    AllBody seed h i e t a ↔ AllBody seed h i e u a := by
  constructor
  · intro every f same admitted
    exact (GenericBinder.evalKept low keep).mp (every f same admitted)
  · intro every f same admitted
    exact (GenericBinder.evalKept low keep).mpr (every f same admitted)

def Table (seed : M → M → Prop) (h i e k t : M) :=
  Free.Laws k t ∧
    (∀ c, lt c k → BooleanValue.Terminal c → ¬ Own i c →
      (bit t c ↔ seed c e)) ∧
    (∀ a, lt (atom 4 i a) k →
      (bit t (atom 4 i a) ↔ AllBody seed h i e t a)) ∧
    Reliable h i e k t

theorem tableDefined (defined : Definable₂ seed) (h i e : M) :
    Definable₂ (fun k t => Table seed h i e k t) := by
  unfold Definable₂ Table Free.Laws negCode atom
  repeat' first
    | apply app₂ (BinderEval.reliableDefined h i e)
    | apply app₂ (allBodyDefined defined h i e)
    | apply app₁ BooleanValue.terminalDef
    | apply app₂ defined
    | apply app₂ BinderEval.ownDefined
    | apply dp_bit
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all

private theorem zeroMark (c e : M) : ¬ mark (num 0 : M) c e :=
  fun hit => not_lt_zero _ (Names.bit_lt hit)

private theorem choose (h i e k t : M) :
    ∃ P, Free.Legal (num 0) (num 0) k (num 0) t P ∧
      (∀ a, k = atom 4 i a → (P ↔ AllBody seed h i e t a)) ∧
      (BooleanValue.Terminal k → ¬ Own i k → (P ↔ seed k e)) := by
  by_cases own : Own i k
  · obtain ⟨a,rfl⟩ := own
    refine ⟨AllBody seed h i e t a,
      Free.leafLegal ⟨i,a,.inr (.inr rfl)⟩
        (fun hit => (zeroMark _ _ hit).elim)
        (fun hit => (zeroMark _ _ hit).elim),?_,?_⟩
    · intro b equal
      have bodies : a = b := (pair_inj (pair_inj (pair_inj equal).2).2).1
      subst b
      exact Iff.rfl
    · intro _ no
      exact (no ⟨a,rfl⟩).elim
  · by_cases terminal : BooleanValue.Terminal k
    · refine ⟨seed k e,?_,fun a eq => (own ⟨a,eq⟩).elim,
        fun _ _ => Iff.rfl⟩
      exact ⟨fun a eq => (terminal.1 a eq).elim,
        fun a b eq => (terminal.2 a b eq).elim,
        fun hit => (zeroMark _ _ hit).elim,fun hit => (zeroMark _ _ hit).elim⟩
    · obtain ⟨P,legal⟩ := Free.chooseBit
        (fun hit => hit.elim
          (fun h => (zeroMark _ _ h).elim) (fun h => (zeroMark _ _ h).elim))
        (fun hit => (zeroMark _ _ hit).elim) t
      exact ⟨P,legal,fun a eq => (own ⟨a,eq⟩).elim,
        fun yes _ => (terminal yes).elim⟩

theorem advance (defined : Definable₂ seed) (correct : Correct h seed)
    (table : Table seed h i e k t) :
    ∃ u, Table seed h i e (S k) u ∧
      ∀ c, lt c k → (bit t c ↔ bit u c) := by
  obtain ⟨P,legal,chosen,other⟩ := choose (seed := seed) h i e k t
  have emptyCompatible : Free.Compatible (num 0) (num 0) k (num 0) t :=
    ⟨table.1,fun c _ => ⟨fun hit => (zeroMark _ _ hit).elim,
      fun hit => (zeroMark _ _ hit).elim⟩⟩
  obtain ⟨u,full,keep,top⟩ := Free.advance emptyCompatible legal
  have atOwn (a : M) (eq : k = atom 4 i a) :
      bit u k ↔ AllBody seed h i e t a := top.trans (chosen a eq)
  refine ⟨u,⟨full.1,?_,?_,?_⟩,keep⟩
  · intro c low terminal own
    rcases lt_succ.mp low with below | eq
    · exact (keep c below).symm.trans (table.2.1 c below terminal own)
    · subst c
      exact top.trans (other terminal own)
  · intro a low
    rcases lt_succ.mp low with below | eq
    · exact ((keep _ below).symm.trans (table.2.2.1 a below)).trans
        (allBodyKept (lt_trans (Choice.rightSmall 4 i a) below) keep)
    · have child : lt a k := by
        rw [← eq]
        exact Choice.rightSmall 4 i a
      calc
        bit u (atom 4 i a) ↔ bit u k := by rw [eq]
        _ ↔ AllBody seed h i e t a := atOwn a eq.symm
        _ ↔ AllBody seed h i e u a := allBodyKept child keep
  · intro c f low own same admitted
    rcases lt_succ.mp low with below | eq
    · have old := table.2.2.2 c f below own same admitted
      exact ⟨fun yes => (keep c below).mp (old.1 yes),
        fun no bitAt => old.2 no ((keep c below).mpr bitAt)⟩
    · subst c
      obtain ⟨a,equal⟩ := own
      have child : lt a k := by
        rw [equal]
        exact Choice.rightSmall 4 i a
      constructor
      · intro positive
        apply (atOwn a equal).mpr
        intro g target valid
        obtain ⟨z,read⟩ := Diagonal.existsLookup g i
        have step : Assignment.Change f i z g :=
          ⟨read,fun j ne y hit => (target j ne y).mp ((same j ne y).mpr hit)⟩
        rw [equal] at positive
        have body := Free.instantiate positive (valid i z read) step
        exact (GenericBinder.sound defined correct table.2.2.2 child target valid).1 body
      · intro negative yes
        have every := (atOwn a equal).mp yes
        rw [equal] at negative
        obtain ⟨z,domain,_,g,next,body⟩ := Free.selectorCounter negative
        have target : Except i e g :=
          fun j ne y => (same j ne y).trans (SubstitutionEnv.away next.1 ne).symm
        have valid := Assignment.preserves admitted domain next.1
        exact (GenericBinder.sound defined correct table.2.2.2 child target valid).2 body
          (every g target valid)

theorem complete (defined : Definable₂ seed) (correct : Correct h seed) (i e k : M) :
    ∃ t, Table seed h i e k t := by
  let R := fun k => ∃ t, Table seed h i e k t
  have dp : Definable R := by
    unfold Definable R
    apply dp_ex
    apply app₂ (tableDefined defined h i e) <;> apply dt_var
  apply induction_on k dp
  · refine ⟨num 0,⟨fun c low => (not_lt_zero _ low).elim,
      fun c low => (not_lt_zero _ low).elim,
      fun a low => (not_lt_zero _ low).elim,
      fun c f low => (not_lt_zero _ low).elim⟩⟩
  · intro j old
    obtain ⟨t,table⟩ := old
    obtain ⟨u,full,_⟩ := advance defined correct table
    exact ⟨u,full⟩

theorem Table.boolean (table : Table seed h i e k t) :
    BooleanValue.Table (Terminal seed i t e) k t := by
  refine ⟨table.1,?_⟩
  intro c low terminal
  by_cases own : Own i c
  · simp [Terminal,own]
  · have old := table.2.1 c low terminal own
    simpa [Terminal,own] using old

theorem Table.read (table : Table seed h i e k t) (low : lt c k) :
    bit t c ↔ Eval seed i t e c := table.boolean.read low

theorem Table.compatible {p s : M} (table : Table seed h i e k t)
    (defined : Definable₂ seed) (correct : Correct h seed)
    (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) :
    Free.Compatible p s k e t := by
  refine ⟨table.1,?_⟩
  intro c low
  constructor
  · intro hit
    have source := live.positive (Free.byPositive hit)
    exact (table.read low).mpr
      ((GenericBinder.sound defined correct table.2.2.2 low (exceptRefl i e) admitted).1 source)
  · intro hit yes
    have source := live.negative (Free.byNegative hit)
    exact (GenericBinder.sound defined correct table.2.2.2 low
      (exceptRefl i e) admitted).2 source ((table.read low).mp yes)

#print axioms advance
#print axioms complete
#print axioms Table.compatible
end LTF.RULES.SeedFilter
