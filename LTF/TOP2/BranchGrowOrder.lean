import LTF.TOP2.BranchGrowWell

/-!
# Comparability of the represented well orders

Use the ordinary difference cut to find the first index omitted
from a subset. This also compares the ordinal indices produced by
two unrelated successor graphs.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.H6.Rank (SubsetOf)
open LTF.B.ArithGraph (InOmega)
variable {α : Type} {r : α → α → Prop} {x y z : α}

def Regular (r : α → α → Prop) (x : α) := G.Ordinal r x ∧ G.W r x

theorem emptyRegular (e : ∀ u, ¬ r u x) : Regular r x :=
  ⟨⟨fun u hu => (e u hu).elim,fun u hu => (e u hu).elim,fun u _ hu => (e u hu).elim⟩,
    G.W.up (fun u hu => (e u hu).elim)⟩

theorem Regular.next (a : Regular r x) (rows : G.Rows r) (s : B.IsSucc r x y) : Regular r y := by
  have cl : G.Closed r y := by
    intro u hu v hv
    apply (s v).mpr
    apply Or.inl
    rcases (s u).mp hu with ux|eq
    · exact a.1.1 u ux v hv
    exact eq ▸ hv
  refine ⟨⟨cl,?_,?_⟩,?_⟩
  · intro u hu
    rcases (s u).mp hu with ux|rfl
    · exact a.1.2.1 u ux
    exact a.1.1
  · intro u v hu hv
    rcases (s u).mp hu with ux|rfl
    · rcases (s v).mp hv with vx|rfl
      · exact a.1.2.2 u v ux vx
      exact .inr (.inl ux)
    exact ((s v).mp hv).elim (fun vx => .inr (.inr vx)) (fun e => .inl e.symm)
  apply G.W.up
  intro u hu
  rcases (s u).mp hu with ux|rfl
  · exact a.2.down ux rows
  exact a.2

section
variable (rows : G.Rows r)
  (dif : B.Valid r (B.ZAx.sep (.neg (.mem 0 1))).form)
include rows dif

private theorem gap (a : Regular r x) (out : ¬ SubsetOf r x y) :
    ∃ u, r u x ∧ ¬ r u y ∧ SubsetOf r u y := by
  obtain ⟨D,g⟩ := separate (p := .neg (.mem 0 1)) dif (fun _ => y) x
  have row (u) : r u D ↔ r u x ∧ ¬ r u y := g u
  have wit : ∃ u, r u x ∧ ¬ r u y :=
    Classical.byContradiction (fun no => out (fun u hu =>
      Classical.byContradiction (fun hy => no ⟨u,hu,hy⟩)))
  obtain ⟨u,ux,uy⟩ := wit
  apply Classical.byContradiction
  intro no
  apply a.2.down ux rows
  refine ⟨D,(row u).mpr ⟨ux,uy⟩,?_⟩
  intro v hv
  obtain ⟨vx,vy⟩ := (row v).mp hv
  apply Classical.byContradiction
  intro stop
  exact no ⟨v,vx,vy,fun z hz => Classical.byContradiction
    (fun zy => stop ⟨z,(row z).mpr ⟨a.1.1 v vx z hz,zy⟩,hz⟩)⟩

variable (extn : ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y)
include extn

private theorem initial (a : Regular r x) (cl : G.Closed r y) (sub : SubsetOf r y x) :
    y = x ∨ r y x := by
  by_cases rev : SubsetOf r x y
  · exact .inl (extn (fun z => ⟨sub z,rev z⟩))
  obtain ⟨u,ux,uy,p⟩ := gap rows dif a rev
  have e : y = u := by
    apply extn
    intro z
    refine ⟨fun h => ?_,p z⟩
    rcases a.1.2.2 z u (sub z h) ux with eq|zu|uz
    · exact (uy (eq ▸ h)).elim
    · exact zu
    exact (uy (cl z h u uz)).elim
  exact .inr (e.symm ▸ ux)

theorem compare (a : Regular r x) (b : Regular r y) :
    x = y ∨ r x y ∨ r y x := by
  by_cases sub : SubsetOf r y x
  · exact (initial rows dif extn a b.1.1 sub).elim
      (fun e => .inl e.symm) (fun h => .inr (.inr h))
  obtain ⟨z,zy,zx,p⟩ := gap rows dif b sub
  have eq := (initial rows dif extn a (b.1.2.1 z zy) p).resolve_right zx
  exact .inr (.inl (eq ▸ zy))

end
#print axioms Regular.next
#print axioms compare
end LTF.TOP2.Branch.Grow
