import LTF.CHOICE.TapeSemantics

/-! Formation, absence and capture-free replacement are read off
earlier rows of the same independent proof tape. -/
namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {A : M → Prop} {R : H.Prior M} {k : w.NumberOps}
open LTF.RULES.RawTree
open LTF.RULES.NormImages (wfImp wfNeg wfAll)
open LTF.DESCENT.Code (arrow each)
open LTF.H6.Choice (negCode)

private theorem apart {i h j : M} (a : lt i h) (b : le h j) : j ≠ i := by
  rintro rfl
  exact lt_irrefl _ (lt_of_lt_of_le a b)

namespace Facts
variable {p x y q m t : M} (h : Facts w R)
include h

theorem formation (r : Source.WF R p t) : Formed p t := by
  rcases r with ⟨i,j,atom,a,b⟩ | ⟨a,rfl,ha⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨i,a,rfl,_,ha⟩
  · rcases atom with rfl | rfl
    · exact ⟨wfEqIntro i j,fun _ l => absentEqIntro (apart a l) (apart b l)⟩
    exact ⟨wfMemIntro i j,fun _ l => absentMemIntro (apart a l) (apart b l)⟩
  · obtain ⟨f,g⟩ := h.formed a t ha
    exact ⟨wfNegIntro f,fun i l => absentNegIntro (g i l)⟩
  · obtain ⟨f,g⟩ := h.formed a t ha
    obtain ⟨f',g'⟩ := h.formed b t hb
    exact ⟨wfImpIntro f f',fun i l => absentImpIntro (g i l) (g' i l)⟩
  obtain ⟨f,g⟩ := h.formed a t ha
  exact ⟨wfAllIntro i f,fun j l => absentAllIntro i (g j l)⟩

theorem absence (r : Source.Absent R p x) : Absent x p := by
  rcases r with ⟨i,j,atom,a,b⟩ | ⟨a,rfl,ha⟩ | ⟨a,b,rfl,ha,hb⟩ | ⟨i,a,rfl,ha⟩
  · rcases atom with rfl | rfl
    · exact absentEqIntro (Ne.symm a) (Ne.symm b)
    exact absentMemIntro (Ne.symm a) (Ne.symm b)
  · exact absentNegIntro (h.absent _ _ ha)
  · exact absentImpIntro (h.absent _ _ ha) (h.absent _ _ hb)
  rcases ha with rfl | g
  · exact absentAllBound _ _
  exact absentAllIntro _ (h.absent _ _ g)

theorem replacementRule (r : Source.Replace R p x y q) : Replaces w p x y q := by
  intro wf e f ch
  rcases r with ⟨a,rfl⟩ | ⟨i,j,u,v,l,b,z⟩ | ⟨a,b,rfl,rfl,sub⟩ |
    ⟨a,b,c,d,rfl,rfl,hs,ht⟩ | ⟨i,a,b,rfl,rfl,ix,iy,sub⟩
  · apply w.agree wf
    intro i hi
    have ne : i ≠ x := by
      rintro rfl
      exact absentNotFree (h.absent _ _ a) hi
    exact (ch.2 _ ne).symm
  · have left := ch.index (i := i) (j := u) l
    have right := ch.index (i := j) (j := v) b
    rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (w.eqAt u v e).trans ((by rw [left,right] :
        w.value e u = w.value e v ↔ w.value f i = w.value f j).trans (w.eqAt i j f).symm)
    exact (w.memAt u v e).trans ((by rw [left,right] :
      w.mem (w.value e u) (w.value e v) ↔ w.mem (w.value f i) (w.value f j)).trans
        (w.memAt i j f).symm)
  · exact (w.negAt b e).trans ((not_congr (h.replaces _ _ _ _ sub (wfNeg wf) e f ch)).trans
      (w.negAt a f).symm)
  · obtain ⟨wa,wb⟩ := wfImp wf
    exact (w.impAt c d e).trans ((imp_congr (h.replaces _ _ _ _ hs wa e f ch)
      (h.replaces _ _ _ _ ht wb e f ch)).trans (w.impAt a b f).symm)
  exact (w.allAt i b e).trans ((forall_congr' fun z =>
    h.replaces _ _ _ _ sub (wfAll wf) _ _ (ch.both ix iy z)).trans (w.allAt i a f).symm)

theorem logical (wf : WF q) (r : Source.Logical R q) : w.Valid q := by
  rcases r with ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩ | ⟨a,b,rfl⟩ |
    ⟨i,a,b,abs,rfl⟩ | ⟨i,rfl⟩ | ⟨a,i,j,b,sub,eq⟩
  · exact w.constant a b
  · exact w.distribute a b c
  · exact w.contra a b
  · exact w.dist (wfImp (wfImp wf).2).1 (h.absent _ _ abs) b
  · exact fun e => (w.eqAt i i e).mpr rfl
  have read := h.replaces a i j b sub
  rcases eq with rfl | rfl
  · have wa := wfAll (wfImp wf).1
    intro e
    apply (w.impAt (each i a) b e).mpr
    intro g
    exact (read wa _ _ (w.replaced e i j)).mpr ((w.allAt i a e).mp g _)
  have wa := (wfImp (wfImp wf).2).1
  intro e
  apply (w.impAt (Code.equal i j) (arrow a b) e).mpr
  intro g
  apply (w.impAt a b e).mpr
  intro ha
  apply (read wa _ _ (w.replaced e i j)).mpr
  rw [← (w.eqAt i j e).mp g]
  exact (w.identity wa e i).mpr ha

theorem closure (r : Source.Closure R p t q) (a : w.Valid p) : w.Valid q := by
  rcases r with ⟨_,rfl⟩ | ⟨j,b,_,old,rfl⟩
  · exact a
  exact w.gen j b (h.closed _ _ _ old a)

end Facts
#print axioms Facts.logical
end LTF.CHOICE.Tape
