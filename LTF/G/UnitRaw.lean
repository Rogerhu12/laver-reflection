import LTF.G.UnitCode
import LTF.G.UnitPA

namespace LTF.G.UnitPA.Coded
open Laver.Arith
open Laver.Arith.Term (var)
open LTF.I (Query Levels)

/-- Full qualification concerns E's two command tests. It is used by
Query.Time. It does not enter the copy graph or the raw edge. -/
def data (fullAt : Form 10) (other : Form 13) : Data where
  path := path
  below := cellBelow (var 0) (var 1)
  history := .and truthTag history
  fullAt := fullAt
  visit := reading other
  start := start

variable (fullAt : Form 10) (other : Form 13)
    (lower upper : Form 9) (sim : Form 10)

def q : Query 8 := (data fullAt other).query

def levels : Levels := (data fullAt other).levels lower upper sim

section Meaning
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem copy_at (ρ : Fin 8 → M) (x y p : M)
    (hp : sat (ext p ρ) (first path)) :
    sat (ext x (ext y ρ)) (levels fullAt other lower upper sim).copy ↔
      sat (ext x (ext p ρ)) (cellBelow (var 0) (var 1)) ∧ x = y := by
  let d := data fullAt other
  change sat _ d.copy ↔ sat _ d.below ∧ _
  rw [d.copy_spec, d.old_spec]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨t,ht,h⟩
    obtain rfl := unique_first d.path ρ p t hp ht
    exact h
  · exact fun h => ⟨_,hp,h⟩

private theorem read_range (d : Data) (ρ : Fin 8 → M) (y z : M)
    (hz : sat (ext z ρ) d.record) :
    let σ := ext y (ext (val ρ Data.zero) (ext (val ρ d.start) (ext z ρ)))
    sat (ext y (ext z ρ)) d.edge ↔
      sat (ext y ρ) d.old ∧ sat (ext (val σ d.query.answer) σ) d.visit := by
  intro σ
  obtain ⟨_,p,_,tag⟩ := (d.record_spec ρ z).mp hz
  rw [Data.edge, sat, sat, d.apply_args]
  have no := not_numeric ρ p y z tag
  refine Iff.trans (b := sat σ d.query.read) ⟨fun h => h no,fun h _ => h⟩ ?_
  rw [Query.read, sat_inst]
  change sat _ (.and d.query.inRange.lift d.visit) ↔ _
  rw [sat_and, sat_lift]
  refine and_congr ?_ Iff.rfl
  change sat σ (.and (.eq (var 1) Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip d.range))) ↔ _
  unfold σ
  rw [sat_and, sat, val_lift, val_lift, val_lift, val_lift, I.sat_skip, I.sat_skip,
    d.range_old ρ y z hz]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

omit [IsPA M] in
private theorem read_tag (ρ : Fin 9 → M) (k x y t : M)
    (tag : sat ρ truthTag) :
    sat (ext t (ext y (ext x (ext k ρ)))) (reading other) ↔
    sat (ext t (ext y (ext x (ext k ρ)))) visit := by
  have pos : sat (ext t (ext y (ext x (ext k ρ)))) truthTag.lift.lift.lift.lift := by
    rw [sat_lift, sat_lift, sat_lift, sat_lift]
    exact tag
  rw [reading, sat_and]
  exact ⟨fun h => h.1 pos,fun h => ⟨fun _ => h,fun h' => (h' pos).elim⟩⟩

/-- At the designated record the alternative reader cannot contribute.
The visit is taken at the answer time in exactly the environment of
the comparison in Query.law. No law is needed for this equation. -/
theorem edge_at (ρ : Fin 8 → M) (y z : M)
    (hz : sat (ext z ρ) (q fullAt other).record) :
    let d := data fullAt other
    let σ := ext y (ext (val ρ Data.zero) (ext (val ρ start) (ext z ρ)))
    sat (ext y (ext z ρ)) (levels fullAt other lower upper sim).edge ↔
      sat (ext y ρ) d.old ∧ sat (ext (val σ d.query.answer) σ) visit := by
  intro d σ
  have a := (d.record_spec ρ z).mp hz
  have tag : sat (ext z ρ) truthTag :=
    ((sat_and (ext z ρ) truthTag history).mp a.1).1
  exact (read_range d ρ y z hz).trans
    (and_congr Iff.rfl (read_tag other (ext z ρ) (val ρ start) (val ρ Data.zero) y
      (val σ d.query.answer) tag))

end Meaning

theorem unit_of_query (Γ : Context 8) :
    (levels fullAt other lower upper sim).Unit ((q fullAt other).law :: Γ) :=
  (data fullAt other).unit Γ lower upper sim

#check copy_at
#check edge_at
#check unit_of_query
#print axioms copy_at
#print axioms edge_at
#print axioms unit_of_query
end LTF.G.UnitPA.Coded
