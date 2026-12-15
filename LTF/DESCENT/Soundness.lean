import LTF.DESCENT.Tape

/-! Soundness for all of the checker's input channels. Only a scheme
occurring on the current tape needs a witness. -/
namespace LTF.DESCENT.World
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.DESCENT.Code
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)
variable {d t q z i j a p : M}

theorem zfTest (ok : Checked t q) (e : t = row a (one 0 (one 7 z)) p) :
    Runs B.Raw.zf (pair z q) (num 1) := by
  let ρ := ext q (ext t (fun _ : Fin 6 => num 0))
  have pr := (I.Lines.prf ρ (.var 1) (.var 0)).mpr ok
  rw [B.prfAt,satUnion,satUnion] at pr
  rcases pr with direct|horn|mix
  · rw [satGraph,valPair] at direct
    exact (LZ.directChecked e direct).2
  · exact (LZ.Catalogue.fixedSource ρ (.var 1) (.var 0) horn a p z e).2
  exact (L1.ZFStep.noSplice ρ a (one 7 z) p e mix).elim

theorem instLine (inst : w.Instances d) (st : Segment d t) (ok : Checked t q)
    (e : t = row a (one 0 (one 8 z)) p) : w.Valid q := by
  obtain ⟨rfl,chk⟩ := TOP3.Leaf.shorten ok e
  rw [e] at st
  obtain ⟨_,_,v,_,_,h,_⟩ := st.wire (drops_start _)
  exact inst _ _ _ v h chk

theorem steps (zf : w.ZF) (inst : w.Instances d) (t : M) : w.On d t := by
  apply strong_induction_on t (w.onDef d)
  intro u ih seg c ok
  have view : Head u := checkedHead (ext u (ext c Fin.elim0)) (.var 0) (.var 1) ok
  cases view with
  | logic q p i a hi => exact w.logical ok hi rfl
  | zf q p z => exact zf z c (zfTest ok rfl)
  | scheme q p m => exact w.instLine inst seg ok rfl
  | mp q p i j a => exact w.modus ih seg ok rfl
  | gen q p i j a => exact w.generalize ih seg ok rfl

theorem sound (zf : w.ZF) (inst : w.Instances d) (ok : Checked d q) : w.Valid q :=
  w.steps zf inst d (Segment.suffix (drops_start _)) q ok

end LTF.DESCENT.World

namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}

theorem Slices.sound (a : Slices A L U) {d q : M} (inst : L.Instances d)
    (ok : I.References.Checked d q) : L.Valid q :=
  L.sound (fun _ _ => a.zf) inst ok

end LTF.DESCENT
