import LTF.RULES.OnePointSource
import LTF.RULES.OnePointConclusion
import LTF.RULES.OnePointSpecialBounds
import LTF.H6.SubMatrix
import LTF.H6.Time

/-! The original final realization cannot have a small checked tape.
The witness is the original arithmetic assignment itself: the actual
instance graph and small ordinary translation force a zero existential
prefix. The trial, count, payload and accepted source are unchanged. -/
namespace LTF.RULES.OnePoint.Original
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.F.Internal
open Laver.Arith (Term Form Proof)
variable {M : Type} [Ops M] [IsPA M]

private theorem sourceTruth {a x c : M}
    (cert : Inst.Cert a (num 2) x (num 0) c)
    (cell : I.Translate.Source.Cell c (num 0) True) :
    LTF.A.Model.Holds x a := by
  have paired := H6.Special.substitution cert (H6.Special.root a)
  obtain ⟨L,large⟩ := cell.1.both paired
  obtain ⟨forced,same⟩ := large (S L) (lt_succ_self L)
  refine ⟨S L,same.1.1,same.1.2,?_⟩
  intro positive _ truth _ closed
  have source := same.2.2 positive truth closed
  have output := forced.2.2 positive truth closed
  exact ⟨source.1,source.2.2.mpr (output.2.mpr trivial)⟩

/-- Both original arithmetic codes are arbitrary internal model elements.
No soundness of all arithmetic or of a new set-theoretic reader is used. -/
theorem checkedZero {n : Nat} (rho : Fin n → M) (b a d : Term n)
    (checked : sat rho (A.Outer.checked I.fixedBackend b a d))
    (small : lt (val rho d) Bounds.proofLimit) :
    ∃ c, val rho b = pair (num 0) c ∧ LTF.A.Model.Holds c (val rho a) := by
  rw [A.Outer.checked,sat_ex] at checked
  obtain ⟨u,checked⟩ := checked
  obtain ⟨q,checked⟩ := (sat_ex ..).mp checked
  simp only [sat_and,sat_instanceGraph,I.Lines.binary,val_lift,val] at checked
  obtain ⟨⟨length,drop,formed,k,x,y,source,output,certificate⟩,
    translated,proof⟩ := checked
  have verified : I.References.Checked (val rho d) q := proof
  have short := OnePoint.conclusionSmall verified small
  have ordinary := SpecialBounds.ordinaryOfSmall translated short
  obtain ⟨c,shape,cells⟩ := Source.ordinarySmall ordinary short
  have fields := pair_inj (output.symm.trans shape)
  have prefixEq : k = num 0 := fields.1
  have matrix : y = c := fields.2
  subst k
  subst y
  have yes := OnePoint.checkedSmall verified small
  have cell : I.Translate.Source.Cell c (num 0) True :=
    (cells (num 0)).changeTruth (iff_true_intro yes)
  exact ⟨x,source,sourceTruth certificate cell⟩

theorem acceptedZero (rho : Fin 3 → M)
    (accepted : sat rho I.datum.accepted)
    (small : lt (rho 0) Bounds.proofLimit) :
    ∃ c, rho 2 = pair (num 0) c ∧ LTF.A.Model.Holds c (rho 1) := by
  have checked : sat rho (A.Outer.checked I.fixedBackend
      (.var 2) (.var 1) (.var 0)) := ((sat_and ..).mp accepted).2
  exact checkedZero rho (.var 2) (.var 1) (.var 0) checked small

/-- Zero leading witnesses make the original trial bound vacuous.
The parameter assignment is used as z, with exactly the old tail. -/
theorem zeroHit (rho : Fin 5 → M)
    (trial : sat rho I.datum.trial)
    (source : ∃ c, rho 4 = pair (num 0) c ∧ LTF.A.Model.Holds c (rho 3)) :
    sat rho I.datum.hit := by
  obtain ⟨c,shape,truth⟩ := source
  have header : sat rho (I.Trial.header (.var 0)) :=
    sound I.Trial.hasLevel rho trial
  rw [I.Trial.header,sat_ex] at header
  obtain ⟨s,header⟩ := header
  have level := ((sat_and ..).mp header).1
  rw [I.Trial.level,sat_ex] at level
  change ∃ rest, rho 0 = pair s rest at level
  obtain ⟨rest,head⟩ := level
  rw [Triple.hit,sat_ex]
  refine ⟨rho 3,?_⟩
  rw [sat_and]
  constructor
  · change sat (ext (rho 3) rho) I.witnessBound
    simp only [I.witnessBound,sat_ex,sat_and]
    refine ⟨s,rest,num 0,c,head,shape,?_⟩
    intro j below
    exact (not_lt_zero j below).elim
  · rw [I.slots,I.payload_slots]
    exact (I.Translate.PrefixPA.unpack (ext (rho 3) rho)
      (.var 5) (.var 4) (.var 0)).mpr
      ⟨num 0,c,shape,drops_start (rho 3),truth⟩

theorem noSmallLocal (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p))
    (small : lt (rho 3) Bounds.proofLimit) : False := by
  let old : Fin 3 → M := fun i => rho i.succ.succ.succ
  let current : Fin 5 → M := fun i => rho i.succ
  have accepted := ctx _ (.tail _ (.tail _ (.head _)))
  change sat rho I.datum.accepted.lift.lift.lift at accepted
  simp only [Form.lift,sat_sub] at accepted
  have source := acceptedZero old accepted small
  have final := soundCtx (H6.Time.finalAt p) rho ctx
  simp only [Form.lift,sat_sub] at final
  rw [Triple.finalAt,sat_and,Triple.batch,sat_and,sat_and] at final
  have trial : sat current I.datum.trial := final.2.1.1
  have miss : ¬ sat current I.datum.hit := final.2.1.2
  exact miss (zeroHit current trial source)

theorem localBound (p : I.Plan) (rho : Fin 6 → M)
    (ctx : SatCtx rho (H6.Time.localCtx p)) :
    le Bounds.proofLimit (rho 3) :=
  le_of_not_lt (noSmallLocal p rho ctx)

/-- Symbolic powers avoid normalizing a closed enormous numeral. -/
def towerTerm {n : Nat} : Nat → Term n
  | 0 => .num 0
  | k + 1 => .pow (.num 2) (towerTerm k)

theorem towerValue {n : Nat} (rho : Fin n → M) (k : Nat) :
    val rho (towerTerm k) = (Bounds.tower k : M) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (pow (num 2)) ih

theorem noSmallPA (p : I.Plan) :
    Proof (H6.Time.localCtx p) (.neg (.lt (.var 3) (towerTerm 13))) := by
  apply I.consequence
  intro N _ _ rho ctx small
  change lt (rho 3) (Bounds.tower 13) at small
  exact noSmallLocal p rho ctx small

#print axioms checkedZero
#print axioms zeroHit
#print axioms noSmallPA
end LTF.RULES.OnePoint.Original
