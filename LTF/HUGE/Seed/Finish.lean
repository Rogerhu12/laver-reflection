import LTF.HUGE.Seed.Derived

/-! From a positive embedding instance to an ultrafilter with all
the indicated concentrations, in every model of the fixed ZFC
language. Completeness then supplies the finite derivation on the
ordinary tape; its instantiation is an internal PA proof. -/
namespace LTF.HUGE.Standard
open G Seed

theorem seedSemantic : ∀ (X : Type) (r : X → X → Prop), ZFC r → ∀ a n,
    Next r a n → HasEmbedding r n → HasMeasure r n := by
  intro X r Z a n succ emb
  obtain ⟨nat,w,l,m,num,hl,hm,above,_,V,W,e,src,tgt,elem,crit⟩ := emb
  obtain ⟨D,K,dom,seq,⟨o,k,empty,start,ord,moved,fixed⟩,step⟩ := crit
  have E := Shift.ofInternal Z hl hm src tgt num elem
  have H : Orbit E w l n D K o k :=
    ⟨nat,num,hl,src,above,dom,seq,empty,start,⟨ord,moved,fixed⟩,step⟩
  exact H.derived (fun no => no a ((succ a).mpr (.inr rfl)))

theorem seed : SeedStatement := by
  intro X r Z a n succ h
  exact (Z.measure n).mpr (seedSemantic X r Z a n succ ((Z.embedding n).mp h))

theorem derivedTape : Finite.SeedProof := seedOfModels (seedMeaning seed)

#check (seed : SeedStatement)
#print axioms seedSemantic
#print axioms seed
#print axioms derivedTape
end LTF.HUGE.Standard
