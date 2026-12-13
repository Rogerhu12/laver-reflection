import LTF.LV.Matching
import LTF.LV.Common

/-! The fixed H5 edge has a common empty member in all inhabited rows.
This proves closure but also rules out every raw Kuratowski pair. We
record the obstruction as PA sequents in the empty context, separately
from the four sequents consumed by L1. -/
namespace LTF.LV
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.L1.Rows (atUn atRel pop)

variable {M : Type}

private theorem allWell (R : M → M → Prop) (b : M)
    (hit : ∀ {x y}, R x y → R b y) (empty : ∀ x, ¬ R x b) (x : M) : G.W R x := by
  rintro ⟨s,xs,step⟩
  obtain ⟨u,_,ub⟩ := step b (hit xs)
  exact empty u ub

/-- Both possible members of the outer doubleton are inhabited.
Neither can be the common empty member. -/
theorem noPair (R : M → M → Prop) (b : M)
    (hit : ∀ {x y}, R x y → R b y) (empty : ∀ x, ¬ R x b)
    (x y p : M) : ¬ G.OP R x y p := by
  rintro ⟨u,v,hu,hv,hp⟩
  have bp := hit ((hp u).mpr (.inl rfl))
  rcases (hp b).mp bp with h | h
  · exact empty x (h.symm ▸ (hu x).mpr (.inl rfl))
  · exact empty x (h.symm ▸ (hv x).mpr (.inl rfl))

variable [Ops M] [IsPA M]

theorem upperAt (ρ : Fin 8 → M) (x : M) : sat (ext x ρ) a.upper :=
  (wellAt edge ρ x).mpr (allWell (rel edge ρ) bot (commonBot ρ) (emptyBot ρ) x)

theorem noSimAt (ρ : Fin 8 → M) (x y : M) : ¬ sat (ext x (ext y ρ)) a.sim := by
  intro h
  obtain ⟨_,_,p,_,op⟩ := (simAt edge ρ x y).mp h
  exact noPair (rel edge ρ) bot (commonBot ρ) (emptyBot ρ) x y p op

theorem universalUpper : Proof [] (.all (L1.Rows.un 1 a.upper 0)) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat, atUn 1, pop 0]
  exact upperAt ρ

/-- In particular, even two identical labels are never related. -/
theorem noSim : Proof [] (.all (.all (.neg (L1.Rows.rel 2 a.sim 1 0)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat, atRel 2, pop 0, pop 1]
  exact noSimAt ρ

/-- The actual quotient membership formula of I.Levels is empty. -/
theorem noMember (j : Fin 12) : Proof [] (.all (.all (.all (.neg (a.member j))))) := by
  apply I.consequence
  intro N _ _ ρ _
  change sat ρ (.all (.all (.all (.neg (.ex (.and (L1.Rows.rel 4 a.edge 0 j)
    (.and (L1.Rows.un 4 a.upper 0) (L1.Rows.rel 4 a.sim 0 1))))))))
  simp only [sat, sat_ex, sat_and, atRel 4, pop 0, pop 1, pop 2, pop 3]
  rintro t u v ⟨x,_,_,h⟩
  exact noSimAt ρ x v h

/-- R05. No downward extension of a falling row is needed here. -/
theorem closed : Proof (r.qualified q) (L1.Rows.closed a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [L1.Rows.closed, sat, atUn 2, pop 0, pop 1]
  exact fun _ _ x _ => upperAt ρ x

/-- R06 for the fixed H5 relation. -/
theorem mirror : Proof (r.qualified q) (L1.Rows.mirror a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [L1.Rows.mirror, sat, atRel 2, pop 0, pop 1]
  exact fun x _ y _ h => (noSimAt ρ x y h).elim

/-- R07 for the same relation and the same eight parameters. -/
theorem compose : Proof (r.qualified q) (L1.Rows.compose a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [L1.Rows.compose, sat, atRel 3, pop 0, pop 1, pop 2]
  exact fun x _ y _ _ _ h _ => (noSimAt ρ x y h).elim

theorem inv : a.Invariant (r.qualified q) :=
  L1.Rows.inv a closed mirror compose matchEdge

end LTF.LV
