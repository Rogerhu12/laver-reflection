import LTF.DESCENT.TrialOffer
import LTF.TOP2.BranchJoint

/-! The data on which PA induction will be used. A row address is
decomposed, reindexed by an internally computed graph, and rebuilt.
Both the ordinary signs and the designated counterexample are read
at this row. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}
open LTF.LA2.Checker (quant)
open LTF.TOP2
variable {A : M → Sign (frame L p d)}
variable {atom : M → M → Prop}

def AtRow (R : M → M → Prop) (d b q e z : M) :=
  ∃ i j x f, z = addr i j x ∧ project d b e x = f ∧ R q (addr i j f)

theorem atRowAddr {R : M → M → Prop} :
    AtRow R d b q e (addr i j x) ↔ R q (addr i j (project d b e x)) := by
  refine ⟨?_,fun h => ⟨i,j,x,_,rfl,rfl,h⟩⟩
  rintro ⟨i',j',x',f,g,rfl,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := addr_inj g
  exact h

theorem dpProject {n : Nat} {E X F : (Fin n → M) → M} (d b : M)
    (he : DT E) (hx : DT X) (hf : DT F) :
    DP (fun σ => project d b (E σ) (X σ) = F σ) :=
  app₄ (R := fun e x f (_ : M) => project d b e x = f) (l := fun _ => num 0)
    (projectDef d b) he hx hf (dt_const _)

theorem rowDef {R : M → M → Prop} (dom : Definable₂ R) (d b : M) :
    Definable₄ (fun q e z (_ : M) => AtRow R d b q e z) := by
  unfold Definable₄ AtRow addr
  repeat' first
    | apply app₂ dom
    | apply dpProject
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem dpRow {R : M → M → Prop} (dom : Definable₂ R) {n : Nat}
    {Q E Z : (Fin n → M) → M} (d b : M) (hq : DT Q) (he : DT E) (hz : DT Z) :
    DP (fun σ => AtRow R d b (Q σ) (E σ) (Z σ)) :=
  app₄ (R := fun q e z (_ : M) => AtRow R d b q e z) (l := fun _ => num 0)
    (rowDef dom d b) hq he hz (dt_const _)

theorem changeDef : Definable₄ (Change (M := M)) := by
  unfold Definable₄ Change
  repeat' first
    | apply dpLookup
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_not
    | apply dp_eq
    | apply dt_var

theorem binderDef : Definable (Binder (M := M)) := by
  unfold Definable Binder quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

def PosRow (v d b a z : M) := ∀ q e, a = pair q e → AtRow (Pos v) d b q e z

def NegRow (v d b a z : M) := ∃ q e, a = pair q e ∧ AtRow (Neg v) d b q e z

def AskRow (v d b a z : M) :=
  (∃ q e, a = pair q e ∧ ¬ Binder q ∧ AtRow (Neg v) d b q e z) ∨
  ∃ i q e f, a = pair (quant i q) e ∧ Change e i (fresh a) f ∧ AtRow (Neg v) d b q f z

theorem posDef (v d b : M) : Definable₂ (PosRow v d b) := by
  have dom : Definable₂ (Pos v) := dpPos (dt_const v) (dt_var 0) (dt_var 1)
  unfold Definable₂ PosRow
  repeat' first
    | apply dpRow dom
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_pair
    | apply dt_var

theorem negDef (v d b : M) : Definable₂ (NegRow v d b) := by
  have dom : Definable₂ (Neg v) := dpNeg (dt_const v) (dt_var 0) (dt_var 1)
  unfold Definable₂ NegRow
  repeat' first
    | apply dpRow dom
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var

theorem askDef (v d b : M) : Definable₂ (AskRow v d b) := by
  have dom : Definable₂ (Neg v) := dpNeg (dt_const v) (dt_var 0) (dt_var 1)
  unfold Definable₂ AskRow fresh S quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dpRow dom
    | apply app₄ changeDef
    | apply app₁ binderDef
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_not
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

#print axioms rowDef
#print axioms askDef
end LTF.DESCENT.Trial
