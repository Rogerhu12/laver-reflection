import LTF.TOPBACK.First
import LTF.TOPBACK.Front
import LTF.TOPBACK.Levels

/-! A bound for each iterate is enough. At index i keep any ordinal
contained in a tracked set, without requiring a definable ambient
action on all objects. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

open LTF.H6.Rank (SubsetOf)
variable {h : X → X} {K V e l a : X} {A : M → X → Prop}

def Band (r : X → X → Prop) (A : M → X → Prop) (i : M) (x : X) :=
  G.Ordinal r x ∧ ∃ Y, A i Y ∧ SubsetOf r x Y

namespace Presentation
variable (p : Presentation M X)

theorem ordinalDef : Definable (fun a => G.Ordinal p.mem (p.read a)) := by
  unfold Definable G.Ordinal
  simp only [p.allNames]
  repeat' first
    | apply app₁ p.closedDef
    | apply app₂ p.edgeDef
    | apply app₂ p.sameDef
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dt_var

theorem subDef : Definable₂ (fun a b => SubsetOf p.mem (p.read a) (p.read b)) := by
  unfold Definable₂ SubsetOf
  simp only [p.allNames]
  apply dp_all
  exact dp_imp (app₂ p.edgeDef (dt_var 0) (dt_var 1))
    (app₂ p.edgeDef (dt_var 0) (dt_var 2))

theorem bandDef (dp : Definable₂ (fun i x => A i (p.read x))) :
    Definable₂ (fun i x => Band p.mem A i (p.read x)) := by
  unfold Definable₂ Band
  simp only [p.someName]
  apply dp_and
  · exact app₁ p.ordinalDef (dt_var 1)
  apply dp_ex
  exact dp_and (app₂ dp (dt_var 1) (dt_var 0))
    (app₂ p.subDef (dt_var 2) (dt_var 0))

end Presentation

theorem Track.orbit (t : Track w d h K V A) (g : House w.mem) (source : Zone w.mem V)
    (s : Carries w.mem h) (graph : GraphOf w.mem h e V)
    (cut : Separator.Cut w.mem V l) (first : Critical.First w.mem l e a)
    (oa : G.Ordinal w.mem a) (small : SubsetOf w.mem a K) :
    Orbit (present w) d l e a (Band w.mem A) := by
  have low (i : M) (hi : le i d) (x : X) (b : Band w.mem A i x) : w.mem x V := by
    obtain ⟨_,Y,step,sub⟩ := b
    exact source.full Y (t.low i hi Y step) x sub
  refine ⟨(present w).bandDef (A := A) t.defined,first,⟨oa,K,t.start,small⟩,?_⟩
  intro i hi x b
  have hx := low i (le_of_lt hi) x b
  obtain ⟨ord,Y,r,sub⟩ := b
  have next : Band w.mem A (S i) (h x) :=
    ⟨(s.ord x).mp ord,h Y,t.step i hi Y r,(s.subsetOf x Y).mp sub⟩
  exact ⟨h x,(cut _).mpr ⟨low _ (succ_le_of_lt hi) _ next,next.1⟩,graph.act g x hx,next⟩

#print axioms Presentation.bandDef
#print axioms Track.orbit
end LTF.TOPBACK
