import LTF.TOPQUOT.WellWorld
import LTF.TOPQUOT.MergeSlices

/-! Passing to the good part keeps cuts, adjunction and exact power.
Foundation follows from the internal definition of a falling row. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Well.Data
variable {w : World M X} (L : Data w)

theorem sub (a b : Part w.mem) :
    G.Sub L.world.mem a b ↔ G.Sub w.mem a.val b.val := by
  constructor
  · intro h z hz
    exact h ⟨z,a.property.down hz L.rows⟩ hz
  exact fun h z hz => h z.val hz

theorem extensional (a b : Part w.mem) :
    (∀ z, L.world.mem z a ↔ L.world.mem z b) → a = b := by
  intro h
  apply Subtype.ext
  apply L.ext
  intro z
  exact ⟨fun hz => (h ⟨z,a.property.down hz L.rows⟩).mp hz,
         fun hz => (h ⟨z,b.property.down hz L.rows⟩).mpr hz⟩

theorem insert : TOP3.Critical.Adjoin L.world.mem := by
  intro a b
  obtain ⟨c,hc⟩ := TOP3.Critical.adjoin L.rows a.val b.val
  have ok : G.W w.mem c := by
    apply G.W.up
    intro z h
    rcases (hc z).mp h with hz|rfl
    · exact a.property.down hz L.rows
    exact b.property
  refine ⟨⟨c,ok⟩,fun x => ?_⟩
  exact (hc x.val).trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem minimal (t : Part w.mem) (ne : ∃ z, L.world.mem z t) :
    ∃ y, L.world.mem y t ∧ ∀ z, L.world.mem z y → ¬ L.world.mem z t := by
  obtain ⟨x,hx⟩ := ne
  apply Classical.byContradiction
  intro no
  apply x.property
  refine ⟨t.val,hx,?_⟩
  intro v hv
  let y : Part w.mem := ⟨v,t.property.down hv L.rows⟩
  apply Classical.byContradiction
  intro miss
  exact no ⟨y,hv,fun z hzy hzt => miss ⟨z.val,hzt,hzy⟩⟩

theorem cuts (s : Slicing w) : Slicing L.world := by
  intro P hp a
  obtain ⟨b,hb⟩ := s _ (L.view.pull hp) a.val
  have ok : G.W w.mem b := G.W.up fun z hz =>
    a.property.down ((hb z).mp hz).1 L.rows
  refine ⟨⟨b,ok⟩,fun x => ?_⟩
  change w.mem x.val b ↔ w.mem x.val a.val ∧ P x
  have h : w.mem x.val b ↔ w.mem x.val a.val ∧ P (L.proj x.val) := hb x.val
  rwa [L.old] at h

theorem ambient (s : Slicing w) : Ambient L.world :=
  ⟨L.extensional,L.insert,L.minimal,L.cuts s⟩

theorem power (bound : ∀ a, G.Row w.mem (fun b => G.Sub w.mem b a)) (x : Part w.mem) :
    G.Row L.world.mem (fun z => G.Sub L.world.mem z x) := by
  obtain ⟨p,hp⟩ := bound x.val
  have ok : G.W w.mem p := by
    apply G.W.up
    intro y hy
    exact G.W.up fun z hz => x.property.down ((hp y).mp hy z hz) L.rows
  exact ⟨⟨p,ok⟩,fun z => (hp z.val).trans (L.sub z x).symm⟩

#print axioms ambient
#print axioms power
end Well.Data
end LTF.TOPQUOT
