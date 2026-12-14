import LTF.TOP2.LanguageGuard
import LTF.TOP2.TagCut
import LTF.TOP2.TagRecord

/-!
# Guarded truth and external test records at one trial

On the copied part, any checked truth history would put the last
cell field on or above the excluded boundary. Only numeric edges
therefore remain at copied destinations bearing the truth tag.
Fresh test records carry the positive descriptor of that same
trial. They keep the original range and the fixed test T.
-/
namespace LTF.TOP2.GuardCut
open Laver.Arith LTF.A.Model LTF.L1
open LTF.G.UnitPA (first numeric)
open LTF.G.UnitPA.Coded (data path q truthTag)
open LTF.L1.Rows (atUn atRel pop)
open LTF.E.Coded.PAQuery (descriptor input)
open LTF.D.Internal.Supply (trial5)

variable (f : Form 10) (o : Form 13) (T : Form 11)
variable {M : Type} [Ops M]

def edge (ρ : Fin 8 → M) (x z : M) :=
  sat (ext x (ext z ρ)) (Guard.guarded f o).edge

def extended (lower upper : Form 9) (sim : Form 10) : I.Levels :=
  Guard.levels f (Extension.extend f o T) lower upper sim

theorem old (ρ : Fin 8 → M) (x z : M) (hz : TagCut.prior f o ρ z) :
    edge f (Extension.extend f o T) ρ x z ↔ edge f o ρ x z := by
  unfold edge
  rw [Guard.edgeAt f (Extension.extend f o T),Guard.edgeAt f o]
  exact and_congr (Extension.old f o T ρ x z hz) Iff.rfl

variable [IsPA M]

theorem oldTruth (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift) (x z : M)
    (hz : TagCut.prior f o ρ z) (tag : sat (ext z ρ) truthTag) :
    edge f o ρ x z ↔ sat (ext x (ext z ρ)) numeric := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have recd := ((Guard.edgeAt f o ρ x z).mp h).2 no tag
    exact TagRecord.record_fresh f o ρ tr z recd hz
  · intro h no
    exact (no h).elim

/-- The payload tag is tested independently of the cell. -/
theorem payload (ρ : Fin 8 → M) (c w a : M) (pos : lt (num 0) w) :
    ¬ sat (ext (pair c (pair w a)) ρ) truthTag := by
  intro h
  rw [truthTag,sat_ex] at h
  obtain ⟨d,h⟩ := h
  obtain ⟨b,h⟩ := (sat_ex ..).mp h
  change pair c (pair w a) = pair d (pair (num 0) b) at h
  have eq := (pair_inj (pair_inj h).2).1
  rw [eq] at pos
  exact lt_irrefl _ pos

/-- One output is selected from the trial and code before quantifying
over x. The guard cannot reject this nontruth descriptor. -/
theorem output (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = E.Coded.PAQuery.pack u) (p : M) (hp : sat (ext p ρ) (first path))
    (code : M) :
    let w := pair (pair p (TagFresh.tail p)) (pair (descriptor u) code)
    ¬ TagCut.prior f o ρ w ∧ ∀ x,
      edge f (Extension.extend f o T) ρ x w ↔ TagCut.guarded f o T ρ code x := by
  intro w
  have no := payload ρ (pair p (TagFresh.tail p)) (descriptor u) code (pair_pos _ _)
  refine ⟨TagFresh.fresh f o ρ p _ hp,fun x => ?_⟩
  exact (Guard.alternative f (Extension.extend f o T) ρ x w no).trans
    (Extension.output f o T ρ (u := u) trial p (TagFresh.tail p) hp
      (TagFresh.fresh f o ρ p (num 0) hp) code x)

variable (lower upper : Form 9) (sim : Form 10)

/-- This is the cut law on the guarded, extended edge itself. Its
result is read on the guarded edge before adding the test records. -/
theorem fromCut (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (cut : sat ρ (Rows.cut (extended f o T lower upper sim))) :
    TagTest.Rows (TagCut.prior f o ρ) (edge f o ρ) (TagCut.guarded f o T ρ) := by
  obtain ⟨σ,_,trial,_⟩ := E.Coded.PAQuery.openTrial8 ρ tr
  intro code a ha
  obtain ⟨p,hp,_⟩ := ((data f o).old_spec ρ a).mp ha
  let w := pair (pair p (TagFresh.tail p)) (pair (descriptor (input σ)) code)
  have observe := (output f o T ρ (u := input σ) trial p hp code).2
  simp only [Rows.cut,sat,sat_ex,sat_and,sat_iff,atUn 1,atUn 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3] at cut
  obtain ⟨b,hb,row⟩ := cut a ((TagCut.namedOld f o T lower upper sim ρ a).mpr ha) w
  have oldB := (TagCut.namedOld f o T lower upper sim ρ b).mp hb
  refine ⟨b,oldB,fun x => ?_⟩
  exact (old f o T ρ x b oldB).symm.trans
    ((row x).trans (and_congr (old f o T ρ x a ha) (observe x)))

/-- For a specified base reader, this particular choice of test
compiles the ten formulas on that base reader's guarded edge. -/
def program : Form 11 := TagTest.program (data f o).old (Guard.guarded f o).edge

theorem requests (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (cut : sat ρ (Rows.cut (extended f o (program f o) lower upper sim))) :
    TagTest.Requests (data f o).old (Guard.guarded f o).edge ρ
      (TagCut.prior f o ρ) (edge f o ρ) :=
  TagTest.requestsOfRows (fromCut f o (program f o) lower upper sim ρ tr cut)
    (fun _ _ _ _ x _ => ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩)

#print axioms old
#print axioms oldTruth
#print axioms output
#print axioms fromCut
#print axioms requests
end LTF.TOP2.GuardCut
