import LTF.EXPORT.LogicalCertificates

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

theorem Certificate.merge {r s : M} (hr : Certificate r) (hs : Certificate s) :
    ∃ B c l, ValidRows Ready B c l ∧ Seen B c l r ∧ Seen B c l s := by
  obtain ⟨B,c,n,rows,hr⟩ := hr
  obtain ⟨C,d,l,other,hs⟩ := hs
  obtain ⟨j,hj,dj⟩ := hs
  obtain ⟨v,dv,step⟩ := other j hj
  have eq : v = s := dv.unique dj
  subst v
  have last : Ready (fun x => Seen B c n x ∨ Seen C d l x) s := by
    apply readyMono _ step
    rintro x ⟨i,hi,di⟩
    exact .inr ⟨i,lt_trans hi hj,di⟩
  obtain ⟨K,t,_,_,_,valid,keep⟩ := joinRows (R := Ready) readyMono rows other last
  exact ⟨K,t,S (add n l),valid,keep _ (.inl hr),keep _ (.inr ⟨j,hj,dj⟩)⟩

theorem buildWithTwo {q r s : M} (formed : Formed q)
    (first : Certificate r) (second : Certificate s)
    (step : ∀ (P : M → Prop) h, P (well q h) → P r → P s → Ready P (line q)) :
    Built q := by
  intro m
  let h := S (add m q)
  have mh : lt m h := lt_succ.mpr (le_add_right m q)
  have qh : lt q h := lt_succ.mpr (le_add_left m q)
  obtain ⟨B,c,l,rows,wf⟩ := formed h qh
  obtain ⟨C,d,n,other,hr,hs⟩ := first.merge second
  have last := step (fun x => Seen B c l x ∨ Seen C d n x) h
    (.inl wf) (.inr hr) (.inr hs)
  obtain ⟨K,t,big,bound,dz,valid,keep⟩ :=
    joinRows (R := Ready) readyMono rows other last
  exact ⟨K,S (add l n),t,big,bound,⟨add l n,lt_succ_self _,rfl,dz⟩,
    valid,h,mh,keep _ (.inl wf)⟩

end LTF.EXPORT.Logical
