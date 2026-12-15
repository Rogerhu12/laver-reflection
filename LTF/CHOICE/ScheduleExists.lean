import LTF.CHOICE.ReadRows
import LTF.CHOICE.CollapseReaches

/-! The induction hypothesis is a history of rows on the predecessors
of t. It suffices to reconstruct the entire forcing at t, prove the
regularity requirement there, and select the next target. -/
namespace LTF.CHOICE.Syntax
open G Lift
variable {X : Type} {r : X → X → Prop} {A : Recipe} {t S γ d : X}

theorem Build.Valid.readyAt {U : Build r S t} {B : Base r} (v : U.Valid B)
    (inf : ∃ x, InductiveSet r x) (s : Height r S t γ)
    (q : Quota r t γ U.L.base U.L.graph d) {H : U.L.Cond → Prop} (J : U.L.Context H) :
    Ready J.mem (J.eval d) := by
  rcases ordinalCases U.F.ord with h|⟨i,n⟩|l
  · obtain ⟨_,a⟩ := inf
    have o := (s.resolve_right (fun z => z.1 h)).2
    rw [q.fixed B (fun z => z.1.2.1 h)]
    exact (Collapse.checkedReady J B a o).2
  · rw [q.fixed B (fun z => nextNotLimit B n z.1)]
    exact v.readyLast n s J
  exact v.readyLimit l s q J

theorem Build.Valid.required {U : Build r S t} {B : Base r} (v : U.Valid B)
    (inf : ∃ x, InductiveSet r x) (w : Rich r) (s : Height r S t γ)
    (q : Quota r t γ U.L.base U.L.graph d) (A : Recipe) :
    A.R r (three U.L.base U.L.graph d) := by
  apply A.ready.dense (P := U.L) (a := fun _ => d)
  intro p
  obtain ⟨H,a,b⟩ := w U.L p
  let J : U.L.Context H := ⟨B.rows,B.sep,a⟩
  exact ⟨H,J,b,v.readyAt inf s q J⟩

namespace Recipe
variable (A : Recipe) (B : Base r) (inf : ∃ x, InductiveSet r x)
  (w : Rich r) (h : Principle A.R A.T r)
include B inf w h

theorem progress : Recursion.Progress r (A.Write r) := by
  intro t S o p
  have e : A.Log r S t := p
  obtain ⟨U⟩ := build B w o e.total e.one
  have u := U.valid B w e
  obtain ⟨γ,g⟩ := heightExists B inf S t
  have ord := g.ord B inf u.growth
  obtain ⟨d,a⟩ := quotaExists U.L B w t γ
  have force := u.required inf w g a A
  have l : Iteration.Ordered r U.L.base U.L.graph :=
    ⟨U.L.refl,fun _ _ _ => U.L.trans⟩
  obtain ⟨ν,n⟩ := h.choose B A.jump.code (x := γ) l force
  obtain ⟨k,f,y,cs⟩ := A.rise.existsNames B U.L d n.1.1.1.1
  obtain ⟨z,m⟩ := entryExists B γ d ν k f y U.L.base U.L.graph
  have zf : A.Write r t S z :=
    ⟨γ,d,ν,k,f,y,U.L.base,U.L.graph,m,g,ord,U.lastTest B w e,l,a,n,cs⟩
  exact ⟨z,zf,fun _ t => writeUnique B zf t⟩

theorem assemble (o : Ordinal r t) :
    ∃ S, ∃ U : Build r S t, A.Log r S t ∧ U.Valid B := by
  obtain ⟨S,e⟩ := A.rule.prefixExists B (A.progress B inf w h) o
  have f : A.Log r S t := e
  obtain ⟨U⟩ := build B w o f.total f.one
  exact ⟨S,U,f,U.valid B w f⟩

#print axioms progress
#print axioms assemble
end Recipe
end LTF.CHOICE.Syntax
