import LTF.HUGE.Collapse.Quantifiers

/-! The matching formulas are a set by separation. It is closed under
all five language constructors, so minimality of the actual language
gives agreement for every code. No induction on external syntax is used. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {M V W n S T F : X}
namespace Witnesses
variable (H : Witnesses r M W n F T) (E : Inverse r e V M W)
include H E

theorem allMatched (source : TOP2.FullTable r n V F S) :
    ∀ a, r a F → Matches r e V M n S T a := by
  obtain ⟨G,g⟩ := E.Z.cut F (matchesDef (e := e) (V := V) (M := M) (n := n) (S := S) (T := T))
  have left := fun s (p : MapsTo r s n V) =>
    source.2 s ((TOP2.mapsTo_iff _ _ _).mp p)
  have right := fun t (q : MapsTo r t n M) =>
    H.target.2 t ((TOP2.mapsTo_iff _ _ _).mp (E.wide q))
  suffices TOP2.Generated r n G from
    fun a h => ((g a).mp (H.lang.2 G this a h)).2
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j u ⟨l,m,node⟩
    refine (g u).mpr ⟨H.lang.1.1 i j u ⟨l,m,node⟩,?_⟩
    intro s t p q c
    rcases node with d|d
    · have h := c.atom p q l m (R := Eq) (fun _ _ _ _ x y => E.equal x y)
      exact ((left s p).1 i j u ⟨l,m,d⟩).trans (h.trans
        ((right t q).1 i j u ⟨l,m,d⟩).symm)
    have h := c.atom p q l m (R := r) E.edge
    exact ((left s p).2.1 i j u ⟨l,m,d⟩).trans (h.trans
      ((right t q).2.1 i j u ⟨l,m,d⟩).symm)
  · rintro a u ⟨l,node⟩
    obtain ⟨h,k⟩ := (g a).mp l
    refine (g u).mpr ⟨H.lang.1.2.1 a u ⟨h,node⟩,?_⟩
    intro s t p q c
    exact ((left s p).2.2.1 a u ⟨h,node⟩).trans
      ((not_congr (k s t p q c)).trans ((right t q).2.2.1 a u ⟨h,node⟩).symm)
  · rintro a b u ⟨l,m,node⟩
    obtain ⟨ha,ka⟩ := (g a).mp l
    obtain ⟨hb,kb⟩ := (g b).mp m
    refine (g u).mpr ⟨H.lang.1.2.2.1 a b u ⟨ha,hb,node⟩,?_⟩
    intro s t p q c
    have j := imp_congr (ka s t p q c) (kb s t p q c)
    exact ((left s p).2.2.2.1 a b u ⟨ha,hb,node⟩).trans
      (j.trans ((right t q).2.2.2.1 a b u ⟨ha,hb,node⟩).symm)
  · rintro i a u ⟨l,m,node⟩
    obtain ⟨h,k⟩ := (g a).mp m
    refine (g u).mpr ⟨H.lang.1.2.2.2 i a u ⟨l,h,node⟩,?_⟩
    intro s t p q c
    exact ((left s p).2.2.2.2 i a u ⟨l,h,node⟩).trans
      ((H.universal E l h p q c k).trans ((right t q).2.2.2.2 i a u ⟨l,h,node⟩).symm)

theorem agreement (source : TOP2.FullTable r n V F S) :
    Internal.Agreement r e n V W F S T := by
  intro s p
  obtain ⟨t,q,c⟩ := E.forward p
  refine ⟨t,E.wide q,?_,fun a h => H.allMatched E source a h s t p q c⟩
  intro i l
  obtain ⟨x,u,_⟩ := read p l
  obtain ⟨y,v,_⟩ := read q l
  exact ⟨x,y,u,v,c i x y u v⟩

end Witnesses
#print axioms Witnesses.agreement
end LTF.HUGE.Standard.Collapse
