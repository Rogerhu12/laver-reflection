import LTF.RULES.LiveExtract
import LTF.RULES.DistCode

/-! Bounded persistent extraction with an arbitrary definable property
of the two finite supports. The property is independent of the challenge;
it need not be monotone under adding new marks. -/
namespace LTF.RULES.Stable
open Laver.Arith LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]

def PropertyStage (w : Form 4) (h : M) (P : M → M → Prop) (z b : M) :=
  ∃ p s, z = pair p s ∧ P p s ∧
    ∃ u v, Free.Mask (Tower.names h) (Choice.chart w) b u v ∧ Free.Includes p s u v

private theorem propertyStageDef (w : Form 4) (h : M)
    {P : M → M → Prop} (defined : Definable₂ P) :
    Definable₂ (PropertyStage w h P) := by
  unfold Definable₂ PropertyStage Free.Includes
  repeat' first
    | apply app₂ defined
    | apply DistCode.maskDef w
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

variable {w : Form 4} {h : M} {P : M → M → Prop}

theorem collectLive (defined : Definable₂ P) (limit : M)
    (every : ∀ b, ∃ p s, lt p limit ∧ lt s limit ∧ P p s ∧
      ∃ u v, Free.Mask (Tower.names h) (Choice.chart w) b u v ∧ Free.Includes p s u v) :
    ∃ p s, Live (Tower.names h) (Choice.chart w) p s ∧ P p s := by
  have bounded (b : M) : ∃ z, lt z (pair limit limit) ∧ PropertyStage w h P z b := by
    obtain ⟨p,s,lp,ls,property,u,v,mask,keep⟩ := every b
    exact ⟨pair p s,pair_lt_pair lp ls,p,s,rfl,property,u,v,mask,keep⟩
  have lower (z b k : M) (small : le k b) :
      PropertyStage w h P z b → PropertyStage w h P z k := by
    rintro ⟨p,s,eq,property,u,v,mask,keep⟩
    exact ⟨p,s,eq,property,u,v,Free.weakenBound mask small,keep⟩
  obtain ⟨z,_,persistent⟩ := Choice.persistent
    (propertyStageDef w h defined) lower (pair limit limit) bounded
  obtain ⟨p,s,eq,property,_⟩ := persistent (num 0)
  refine ⟨p,s,?_,property⟩
  intro b
  obtain ⟨a,d,other,_,u,v,mask,keep⟩ := persistent b
  obtain ⟨rfl,rfl⟩ := pair_inj (eq.symm.trans other)
  exact ⟨u,v,mask,keep⟩

#print axioms collectLive
end LTF.RULES.Stable
