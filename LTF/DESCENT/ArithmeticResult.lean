import LTF.TOPQUOT.Probes
import LTF.DESCENT.ArithmeticTrial
import LTF.DESCENT.ReadAssembleResult
import LTF.DESCENT.SampleLate

/-! The same two observations give exact graph rows and a truth
relation for every assignment, including nonstandard ones. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.RULES.LongTrial.Number
open LTF.TOP2.Branch (Traced)
open LTF.TOPQUOT (ofTrial)
variable {M : Type} [Ops M] [IsPA M] {V F : M → Prop}

theorem plots (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
    (fst : Traced V Forward) (snd : Traced V Back) : Readout.Plots (ofTrial d t a) := by
  let D := ofTrial d t a
  obtain ⟨pairs,push⟩ := tracedForward fst
  have opPair (x y : M) : D.opName x y (ordered x y) :=
    ⟨_,_,pairs x x,pairs x y,pairs _ _⟩
  constructor
  intro tag tg
  refine ⟨graphSlot tag,?_,?_⟩
  · intro i j hi hj
    exact ⟨_,push tag i j tg hi hj,_,opPair i j,opPair _ _⟩
  intro u hu
  obtain ⟨i,j,hi,hj,e⟩ := tracedBack snd tg hu
  have h := D.opAt (opPair (ordered i j) (witness (op tag i j)))
  have he := D.eq_cls.mpr (show D.E u (ordered (ordered i j) (witness (op tag i j))) from e)
  rw [← he] at h
  exact ⟨i,j,hi,hj,_,opPair i j,D.opBack h⟩

theorem matrix (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
    (L : TOPQUOT.Kit (ofTrial d t a).raw) (df : Definable F)
    (tr : ∀ n, ∃ k U W, lt n k ∧ Observations k U W ∧
      (∀ i, lt i n → (V i ↔ U i)) ∧ (∀ i, lt i n → (F i ↔ W i)))
    (k c : M) : L.world.MatrixAt k c := by
  have obs : Traced V (fun k U => Forward k U ∧ Back k U) := by
    intro n
    obtain ⟨m,U,W,l,b,r,_⟩ := tr n
    exact ⟨m,U,l,⟨b.1,b.2.1⟩,r⟩
  have late := Readout.lateSample (V := V) (F := F) (by
    intro n
    obtain ⟨m,U,W,l,b,r,s⟩ := tr n
    exact ⟨m,U,W,l,b.2.2,r,s⟩)
  have graphs := plots d t a (obs.map (fun _ _ e => e.1)) (obs.map (fun _ _ e => e.2))
  exact Readout.fromPlots (D := ofTrial d t a) L (fun c e => F (pair c e))
    (app₁ df (dt_pair (dt_var 0) (dt_var 1))) late graphs k c

#print axioms plots
#print axioms matrix
end LTF.DESCENT.Digit
