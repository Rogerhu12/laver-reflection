import LTF.TOPQUOT.OfTrial
import LTF.TOPQUOT.Move
import LTF.TOPQUOT.Graph
import LTF.TOPJOIN.Interface

/-! From the simultaneous observations to actual elementary
substructures and the graph on the first quotient. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

namespace Table
variable (D : Table M)

theorem atChange {e i x f p : M} (wf : WF p) (ch : Assignment.Change e i x f) :
    D.raw.atSlot p e i (D.cls x) ↔ D.V (pair p f) := by
  have h := (Off.ofChange D.raw.toNaming ch).compare
  have eq : D.raw.value f i = D.cls x := D.valueAt ch.1
  rw [eq] at h
  exact (D.reading.congr p h).trans (D.transfer wf f)

theorem oldAt {z e : M} (old : Below D.raw (D.cls z) e) {j x : M} (hx : Lookup e j x) :
    D.R x z := by
  have r := old j
  rw [D.valueAt hx] at r
  exact r

theorem atWitness {p e i : M} (wf : WF p) (yes : ∃ y, D.raw.atSlot p e i y) :
    ¬ D.V (pair (each i (negCode p)) e) := by
  intro h
  obtain ⟨y,hy⟩ := yes
  have n := (D.all _ _ _).mp h _ _ (D.raw.writes e i y)
  exact (D.neg _ _).mp n ((D.transfer wf _).mp hy)

end Table

section
variable {V : M → Prop} (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
theorem namedSegment {z : M} (s : TOPJOIN.Segment V z) :
    Segment (ofTrial d t a).raw ((ofTrial d t a).cls z) := by
  refine ⟨s.1,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := (ofTrial d t a).rep x
    obtain ⟨v,rfl⟩ := (ofTrial d t a).rep y
    exact s.2.1 v u hy hx
  intro p e i wf old yes
  obtain ⟨x,f,hx,ch,m⟩ := s.2.2 i (negCode p) e (fun _ _ l => (ofTrial d t a).oldAt old l)
    ((ofTrial d t a).atWitness wf yes)
  exact ⟨(ofTrial d t a).cls x,hx,((ofTrial d t a).atChange wf ch).mpr (Classical.byContradiction
    (fun no => m ((t.neg _ _).mpr no)))⟩

theorem namedPair {x y p : M} (m : TOPJOIN.PairAt V x y p) :
    G.OP (ofTrial d t a).edge ((ofTrial d t a).cls x) ((ofTrial d t a).cls y) ((ofTrial d t a).cls p) := by
  obtain ⟨b,c,r,s,u⟩ := m
  exact ⟨(ofTrial d t a).cls b,(ofTrial d t a).cls c,(ofTrial d t a).two r,(ofTrial d t a).two s,(ofTrial d t a).two u⟩

variable {n : M} (c : TOPJOIN.Common n V)
include c in
theorem namedShift : (ofTrial d t a).Shift :=
  (ofTrial d t a).shift (a.equiv.symm c.defaultFixed) c.transfer

include c in
theorem namedGraph (u : (ofTrial d t a).Shift) :
    Graph (ofTrial d t a).edge u.map ((ofTrial d t a).cls TOPJOIN.lower) ((ofTrial d t a).cls TOPJOIN.graph) where
  total := by
    intro x hx
    obtain ⟨b,rfl⟩ := (ofTrial d t a).rep x
    obtain ⟨p,hp,m⟩ := c.total b hx
    exact ⟨(ofTrial d t a).cls p,hp,namedPair d t a m⟩
  sound := by
    intro x hx
    obtain ⟨b,rfl⟩ := (ofTrial d t a).rep x
    obtain ⟨z,hz,m⟩ := c.exactGraph b hx
    exact ⟨(ofTrial d t a).cls z,hz,namedPair d t a m⟩

end
#print axioms namedSegment
#print axioms namedShift
#print axioms namedGraph
end LTF.TOPQUOT
