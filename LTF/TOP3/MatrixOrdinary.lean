import LTF.TOP3.MatrixPositiveOutput
import LTF.TOP3.PayRead

/-! In the selected host the ordinary branch records both the
original translation and the failed numerical prefix. The special
branch is excluded by the same count trial. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Laver.Arith
open LTF.I.References (Checked)
open LTF.TOP3.Command.Syntax (limit peak)
open Relative (Scale Look)
open Heredity (Rows Graded)
variable {raw : M → M → M → Prop}


open Syntax (payment)
variable {q : M}

open LTF.A.Model.Cutoff
open LTF.I.Translate.PrefixPA (Accept)

def Rejected (q : M) :=
  ∃ k c, sat (LTF.A.Model.ext (pair k c) (LTF.A.Model.ext q Fin.elim0))
    I.Translate.ordinary ∧ ¬ Accept k c (num 0)

theorem fromSource (host : High.Host (High.args b a n)) (src : High.Source b a q) :
    Rejected q := by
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
  have read : H6.Binders.InstanceAt (LTF.A.Model.ext m (LTF.A.Model.ext k (High.args b a n))) u := by
    rw [H6.Binders.InstanceAt,sat_instanceGraph]
    exact ⟨l,len,formed,k,m,c,head,tag,cert⟩
  have bad : ¬ I.Translate.PrefixPA.Accept k c (num 0) :=
    fun yes => High.Host.noTruth _ host (SUPPLY.Numeric.instancePayload _ k m u c read tag yes)
  exact ⟨k,c,std,bad⟩

#print axioms fromSource
end LTF.TOP3.Command.Age.Matrix
