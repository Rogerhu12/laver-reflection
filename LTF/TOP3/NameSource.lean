import LTF.TOP3.NameCompiler
import LTF.TOP3.PayRead
import LTF.TOP3.WireCost

/-! The special branch is excluded by the actual count trial.
The ordinary branch is read at exactly the output code in Checked.
The argument works for every starting world and assignment. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}

open LTF.I.References (Checked)

theorem source (J : Setup T η H ℓ X n r) (K : Kernels J.chain.series J.base r J.high)
    (host : High.Host (High.args b a n)) (src : High.Source b a q) (checked : Checked n q)
    {w z : World J.chain.series J.base n}
    (step : (frame J.chain.series J.base n).Step q w z) :
    (signs J.chain.series J.base r J.high q).neg z := by
  obtain ⟨_,u,inst,tr⟩ := src
  have first : H6.Special.Instance b a u := H6.Special.decode _ _ _ _ inst
  have no : ¬ sat (LTF.A.Model.ext u (LTF.A.Model.ext q Fin.elim0))
      (I.Translation.special (.var 0) (.var 1)) := by
    intro h
    rw [I.Translation.special,sat_ex] at h
    obtain ⟨k,t⟩ := h
    have fixed : H6.Special.Instance (num A.sigmaBlock.code) (pair k (num 0)) u :=
      H6.Special.decode _ _ _ _ ((sat_and ..).mp t).1
    exact High.Host.noRecognized host first fixed
  have std := (I.Lines.binary (LTF.A.Model.ext u (LTF.A.Model.ext q Fin.elim0)) I.Translate.ordinary
    (.var 0) (.var 1)).mp ((sat_and ..).mp (tr no)).2
  change sat (LTF.A.Model.ext u (LTF.A.Model.ext q Fin.elim0)) I.Translate.ordinary at std
  rw [sat_instanceGraph] at inst
  obtain ⟨l,len,formed,k,m,c,head,tag,cert⟩ := inst
  change b = pair k m at head
  change u = pair k c at tag
  rw [tag] at std
  have result := ordinary (J := J) (k := k) (x := c) (p := q) K std
  have read : H6.Binders.InstanceAt (LTF.A.Model.ext m (LTF.A.Model.ext k (High.args b a n))) u := by
    rw [H6.Binders.InstanceAt,sat_instanceGraph]
    exact ⟨l,len,formed,k,m,c,head,tag,cert⟩
  have bad : ¬ I.Translate.PrefixPA.Accept k c (num 0) :=
    fun yes => High.Host.noTruth _ host (SUPPLY.Numeric.instancePayload _ k m u c read tag yes)
  exact result.reject bad (Wire.checkedLow checked) step

#print axioms source
end LTF.TOP3.Command.Names.Decode
