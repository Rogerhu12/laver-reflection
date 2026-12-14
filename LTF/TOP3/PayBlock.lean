import LTF.TOP3.PayMatrix

/-! T3-R. Opening an arbitrary internal existential prefix. Positive
truth only requires the chosen witness at each stage, so unbounded
existentials introduce no uniform collection assumption. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.PrefixPA (Accept)

def BlockOK (k x d : M) := ∃ p, Derived program (blockRow k x d p) ∧
  ∀ a, Drops a d (num 0) → Accept k x a →
    Large (fun b => ∀ e, Input a d e → Room e p b → Pos p e)

private theorem blockDef (x n : M) :
    Definable (fun k => ∀ d, add d k = n → BlockOK k x d) := by
  have der := derivedDef (M := M) program
  unfold Definable BlockOK blockRow Accept Large
  repeat' first
    | apply app₁ der
    | apply dpInput
    | apply dpRoom
    | apply app₂ positiveDef
    | apply app₂ SUPPLY.Output.holdsDef
    | apply H.dp_drops
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem blockZero (h : MatrixOK x d) : BlockOK (num 0) x d := by
  obtain ⟨p,pr,hp⟩ := h
  refine ⟨p,Rows.endRow pr,?_⟩
  intro a da yes
  have bit := (I.Translate.PrefixPA.zero ..).mp yes
  exact Large.map (hp a da).2 fun b response e input room => (response e input room).1 bit

theorem blockSucc (h : BlockOK k x (S d)) : BlockOK (S k) x d := by
  obtain ⟨p,pr,hp⟩ := h
  refine ⟨_,Rows.wrapRow pr,?_⟩
  intro a da yes
  obtain ⟨i,hi⟩ := (I.Translate.PrefixPA.succ ..).mp yes
  have child := hp _ (drops_next i da) hi
  apply (child.both ((Large.bound (num 5)).both (Large.bound (History.beta i)))).map
  rintro b ⟨f,small,pay⟩ e input r
  apply r.witness (Names.finite_dom i (num 0)) (le_of_lt pay)
  intro t m rt
  have nat := (rt.down (conjLeft_lt ..)).natural (le_of_lt small) m.1.1
  exact Free.Intro.both (nat.1 ⟨i,rfl⟩) (f t (extend input m) (rt.down (conjRight_lt ..)))

theorem block (h : MatrixOK x d) : BlockOK d x (num 0) := by
  suffices f : ∀ j, add j d = d → BlockOK d x j from f _ (zero_add d)
  apply induction_on d (blockDef x d)
  · intro j eq
    rw [add_zero] at eq
    subst j
    exact blockZero h
  · intro k ih j eq
    rw [add_succ,← succ_add] at eq
    exact blockSucc (ih _ eq)

private theorem emptyInput (e : M) : Input (num 0) (num 0) e := by
  refine ⟨drops_start _,?_⟩
  intro j l eq
  rw [add_succ] at eq
  exact (succ_ne_zero _ eq.symm).elim

theorem realize (K : Kernels M) (formed : Formed (pair d x) (num 0))
    (yes : Accept d x (num 0)) :
    ∃ p, Binders.Prov d x (num 0) p ∧ Binders.Realizes (num 0) (num 0) p := by
  obtain ⟨p,pr,h⟩ := block (matrix K formed)
  obtain ⟨B,pay⟩ := h _ (drops_start _) yes
  obtain ⟨e,r⟩ := init p (S B)
  refine ⟨p,Rows.prov pr,e,⟨drops_start _,?_⟩,r.1,
    pay _ (lt_succ_self _) e (emptyInput e) r⟩
  intro j l eq
  rw [add_succ] at eq
  exact (succ_ne_zero _ eq.symm).elim

#print axioms block
#print axioms realize
end LTF.TOP3.Signs
