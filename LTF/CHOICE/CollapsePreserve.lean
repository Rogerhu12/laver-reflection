import LTF.CHOICE.CollapseTable
import LTF.CHOICE.CollapseEval

/-! Preservation of dependent choice by internal closure.  At limit
stages one uses the entire ground graph, never an external sequence. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d : X}

theorem preserveDC (ord : Ordinal r d) (dc : DC r d) (cl : ClosedThrough P d) :
    DC C.mem (C.check B d) := by
  intro K A ser
  obtain ⟨k,hk⟩ := C.rep K
  obtain ⟨U,mu,c⟩ := B.rows.cover k
  obtain ⟨E,env⟩ := C.envelope U
  have sub : ∀ x, C.mem x K → C.mem x E :=
    fun x m => (env x).mpr (C.insideDown c ⟨k,mu,hk⟩ m)
  obtain ⟨V,prod⟩ := B.toSets.product P.base U
  obtain ⟨G,n,entry⟩ := C.nameTable B prod env
  obtain ⟨D,dp,ho,read⟩ := observeNames C B (actsFormula C.mem G K A)
  obtain ⟨f,mf,run⟩ := dc.trace B.toSets ord cl dp ho prod ⟨k,mu⟩ C.gen
    (A := fun t x => Acts C.mem G K A (C.check B t) (C.eval x)) read
  have S := LTF.CHOICE.Poset.sets C B.toSets
  obtain ⟨h,mh,img⟩ := S.image (oldMap (C.initial B) mf) n
  refine ⟨h,guardedSolution S (C.checkOrdinal B d ord) ser sub ⟨mh,?_⟩⟩
  intro i y e
  obtain ⟨a,u,m⟩ := (img.read S.rows).mp e
  obtain ⟨j,z,rfl,rfl,hit⟩ := oldEntry (C.initial B) u
  obtain ⟨t,q,x,hist,op,allow⟩ := run j z hit
  rw [single n m (entry z q x (mf.2.2 j z hit) op)]
  have his := checkHistory (C.initial B) B.rows S mf ord (inDomain mf hit) hist
  obtain ⟨t',hh,im⟩ := img.history S his
  refine ⟨t',hh,?_⟩
  rintro ⟨z',mz,ok⟩
  obtain ⟨v,mv,rfl⟩ := (env _).mp mz
  obtain ⟨w,iw,hx⟩ := allow ⟨v,mv,t',im,ok⟩
  rw [im.unique S iw]
  exact hx

#print axioms preserveDC
end LTF.CHOICE.Poset.Context
