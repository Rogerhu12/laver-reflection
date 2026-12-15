import LTF.DESCENT.LiftEnv
import LTF.DESCENT.Tests

/-! Tarski–Vaught for arbitrary internal matrices. The choice of
an assignment in the upper level precedes the choice of the formula. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.DESCENT.World (unionBody powerBody sliceBody premise imageBody)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

variable {ι : X → Y}

def Old (U : World M Y) (ι : X → Y) (f : M) :=
  ∀ k, ∃ x, ι x = U.value f k

def Witnesses (U : World M Y) (ι : X → Y) :=
  ∀ p f i, WF p → Old U ι f → (∃ y, U.atSlot p f i y) →
    ∃ x, U.atSlot p f i (ι x)

theorem tarski (m : LabelMap L U ι)
    (inj : ∀ {x y}, ι x = ι y → x = y)
    (mem : ∀ x y, U.mem (ι x) (ι y) ↔ L.mem x y)
    (witness : Witnesses U ι) : Elementary L U ι := by
  refine ⟨m.transport,?_⟩
  let P := fun p => ∀ e f, Related L U ι e f → (L.holds p e ↔ U.holds p f)
  have defn : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply m.relatedDef <;> apply dt_var
    apply dp_iff
    · apply app₂ L.defined <;> apply dt_var
    apply app₂ U.defined <;> apply dt_var
  intro q e f w r
  suffices P q from this e f r
  apply onFormula P defn _ _ _ _ _ w
  · intro i j a b rel
    rw [L.eqAt,U.eqAt,rel i,rel j]
    exact ⟨congrArg ι,inj⟩
  · intro i j a b rel
    rw [L.memAt,U.memAt,rel i,rel j,mem]
  · intro p _ ih a b rel
    rw [L.negAt,U.negAt,ih a b rel]
  · intro p z _ _ ih jh a b rel
    rw [L.impAt,U.impAt,ih a b rel,jh a b rel]
  intro i p hp ih a b rel
  rw [L.allAt,U.allAt]
  constructor
  · intro all y
    apply Classical.byContradiction
    intro bad
    have old : Old U ι b := fun k => ⟨L.value a k,(rel k).symm⟩
    obtain ⟨x,hx⟩ := witness _ b i (wfNegIntro hp) old ⟨y,(U.negAt _ _).mpr bad⟩
    exact (U.negAt _ _).mp hx ((ih _ _ (rel.put i x)).mp (all x))
  · exact fun all x => (ih _ _ (rel.put i x)).mpr (all (ι x))

end LTF.DESCENT
