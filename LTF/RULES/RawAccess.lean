import LTF.RULES.RawRun

/-! Actual Raw list reads agree with model-internal Drops and Gets. -/
namespace LTF.RULES.RawAccess
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open RawRun

variable {M : Type} [Ops M] [IsPA M]
variable {a b f : B.Raw.A} {x u v y : M}

theorem pack (ha : Runs a x u) (hb : Runs b x v) :
    Runs (.pair a b) x (pair u v) :=
  pairIff.mpr ⟨u,ha,v,hb,rfl⟩

theorem head (ha : Runs a x (pair u v)) : Runs a.hd x u :=
  hdIff.mpr ⟨pair u v,ha,.inr ⟨v,rfl⟩⟩

theorem tail (ha : Runs a x (pair u v)) : Runs a.tl x v :=
  tlIff.mpr ⟨pair u v,ha,.inr ⟨u,rfl⟩⟩

theorem compose (ha : Runs a x u) (hf : Runs f u y) : Runs (.comp f a) x y :=
  compIff.mpr ⟨u,ha,hf⟩

def tailStep : B.Raw.A := B.Raw.A.id.tl.comp B.Raw.A.id.tl.tl

theorem tailStepAt (x i a b : M) :
    Runs tailStep (pair x (pair i (pair a b))) b :=
  compose (tail (tail (show Runs B.Raw.A.id
    (pair x (pair i (pair a b))) (pair x (pair i (pair a b))) from rfl)))
    (tail (show Runs B.Raw.A.id (pair a b) (pair a b) from rfl))

theorem dropsRun (x : M) {t i u : M} (drop : Drops t i u) :
    RawRec.Rec (Runs tailStep) x t i u := by
  let dr := RawRec.runDef (M := M) tailStep
  have dd := drops_def t
  let P := fun i => ∀ u, Drops t i u → RawRec.Rec (Runs tailStep) x t i u
  have dp : Definable P := by
    unfold Definable P RawRec.Rec RawRec.Closed le S
    repeat' first
      | apply app₂ dd
      | apply app₂ dr
      | apply dp_mark
      | apply dt_pair
      | apply dt_add
      | apply dt_const
      | apply dt_var
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_all
  suffices P i from this u drop
  apply induction_on i dp
  · intro u du
    rw [drops_zero.mp du]
    exact fun _ h => h.1
  · intro i ih u du
    obtain ⟨a,_,_,_,_,prev⟩ := drops_pair.mp du
    exact (RawRec.next dr (RawRun.regular tailStep).1 (RawRun.regular tailStep).2).mpr
      ⟨pair a u,ih _ prev,tailStepAt x i a u⟩

theorem access {a b : B.Raw.A} {x t i y : M}
    (ha : Runs a x t) (hb : Runs b x i) (get : Gets t i y) :
    Runs (B.Raw.A.atPos a b) x y := by
  obtain ⟨v,_,drop⟩ := get
  have iter : Runs (B.Raw.A.iter B.Raw.A.id.tl a b) x (pair y v) :=
    (RawRec.runPrim a b tailStep x (pair y v)).mpr
      ⟨t,ha,i,hb,dropsRun x drop⟩
  exact head iter

theorem read {a b : B.Raw.A} {x t i y z : M}
    (ha : Runs a x t) (hb : Runs b x i)
    (got : Runs (B.Raw.A.atPos a b) x y) (get : Gets t i z) : y = z :=
  RawRun.unique got (access ha hb get)

#print axioms dropsRun
#print axioms access
#print axioms read
end LTF.RULES.RawAccess
