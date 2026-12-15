import LTF.CHOICE.LiftOrderLocal

/-! The history used by the syntactic test stores exactly the row
parameters and the order reported by the iteration. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

namespace OrderCode
variable (A : OrderCode)
variable {D : Policy P} {U : Parameters X}

def AlignedAt (U : Parameters X) (r : X → X → Prop) (levels f S i : X) :=
  ∃ γ d ν k l pool, ∃ Q : Poset r, Reports r f i Q ∧ Params U r i d k l ∧
    (∀ u, Reads r levels i u ↔ u = pool) ∧
    ∀ γ' d' ν' k' l' pool' a' g', Fields r S i γ' d' ν' k' l' pool' a' g' ↔
      γ' = γ ∧ d' = d ∧ ν' = ν ∧ k' = k ∧ l' = l ∧ pool' = pool ∧
        a' = Q.base ∧ g' = Q.graph

theorem labelIff (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (row : AlignedAt U r levels f S i) (n : X) : A.HasName r S i n ↔ D.names f i n := by
  obtain ⟨γ,d,ν,k,l,pool,Q,h,u,v,e⟩ := row
  apply Iff.trans _ (F.recipe.label h u v).symm
  constructor
  · rintro ⟨a,b,c,j,s,y,z,g,m,o,p⟩
    obtain ⟨_,rfl,_,rfl,rfl,rfl,rfl,rfl⟩ := (e _ _ _ _ _ _ _ _).mp m
    exact ⟨o,(A.acceptIff B w Q _ _ _ _).mp p⟩
  rintro ⟨m,k'⟩
  exact ⟨γ,d,ν,k,l,pool,Q.base,Q.graph,
    (e _ _ _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    m,(A.acceptIff B w Q _ _ _ _).mpr k'⟩

theorem listedIff (B : Base r) (row : AlignedAt U r levels f S i) (rep : Reports r f i Q) :
    Listed r S i b g ↔ b = Q.base ∧ g = Q.graph := by
  obtain ⟨γ,d,ν,k,l,pool,J,h,_,_,e⟩ := row
  obtain ⟨u,v⟩ := rep.same (h.get B.toSets)
  constructor
  · rintro ⟨a,c,p,m,n,y,w⟩
    obtain ⟨_,_,_,_,_,_,a',b'⟩ := (e _ _ _ _ _ _ _ _).mp w
    exact ⟨a'.trans u,b'.trans v⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨γ,d,ν,k,l,pool,(e _ _ _ _ _ _ _ _).mpr
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,u.symm,v.symm⟩⟩

theorem edgeIff (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (row : AlignedAt U r levels f S i) (m : r i t) (n : r i D.tail)
    (empty : ∀ p : P.Cond, ∀ z, ¬ r z p.val) (x y : L.Cond) :
    A.AtEdge r S i x.val y.val ↔ D.compare f i x.val y.val := by
  obtain ⟨Q,rep,res⟩ := F.prev i m
  obtain ⟨p,trim⟩ := F.trim x n res
  have one := (F.extra x).2.2 i n
  apply Iff.trans _ (F.localOrder x y n rep (z := p) trim).symm
  constructor
  · rintro ⟨b,g,q,e,a,j,c,em,df,sub⟩ H C mem u v z l
    obtain ⟨rfl,rfl⟩ := (listedIff B row rep).mp j
    have eq := c.unique B.toSets trim
    subst q
    have h := (A.checkIff B w Q p u a).mp (sub u v) C mem
    exact (df.member C em one z).mp (h z l)
  intro h
  let e := (F.head x).val
  obtain ⟨a,df⟩ := Stock.defaultExists r e x.val i
  refine ⟨Q.base,Q.graph,p.val,e,a,(listedIff B row rep).mpr ⟨rfl,rfl⟩,trim,
    empty (F.head x),df,?_⟩
  intro u v
  apply (A.checkIff B w Q p u a).mpr
  intro H C mem z l
  exact (df.member C (empty (F.head x)) one z).mpr (h C mem u v z l)

#print axioms edgeIff
end OrderCode
end LTF.CHOICE.Syntax
