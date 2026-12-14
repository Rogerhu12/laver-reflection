import LTF.TOP2.TagMarker
import LTF.TOP2.TagNoUniversal
import LTF.LW.Outside

/-!
# The unrestricted truth branch produces an old universal row

At the designated record the answer supplies a visit. LW.visitData
permits a replacement cell having the same second field. Keep its
first field at the path marker and put zero in its seventh field.
With a positive marker the resulting label belongs to the old
component, and its raw row is exactly that component.

This concerns the literal Coded reader with an arbitrary alternative
branch. The replacement is used as a raw destination only. It is
never asserted to be a qualified history.
-/
namespace LTF.TOP2.TagTruth
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data first unique_first positive positive_spec not_numeric)
open LTF.G.UnitPA.Coded (data path q history truthTag reading visit start)
open LTF.TOP2.TagCut (prior oldEdge)

variable {M : Type} [Ops M] [IsPA M]
variable (f : Form 10) (o : Form 13) (ρ : Fin 8 → M)

private def observation (y z : M) : Fin 13 → M :=
  Extension.slots ρ (Extension.arrival ρ y z) y (val ρ Data.zero) (val ρ start) z

private theorem selected (law : sat ρ (q f o).law) :
    ∃ p x z, sat (ext p ρ) (first path) ∧ sat (observation ρ x z) visit := by
  let d := data f o
  obtain ⟨z,hz,_,row⟩ := d.same_record ρ law
  obtain ⟨h,p,hp,pos⟩ := (d.record_spec ρ z).mp hz
  have tag := ((sat_and (ext z ρ) truthTag history).mp h).1
  let x : M := pair (num 0) (num 0)
  have hx : prior f o ρ x := TagMarker.number f o ρ p hp (num 0)
  have edge := (row x).mpr ⟨x,(d.copy_spec ρ x x).mpr ⟨hx,rfl⟩⟩
  have read := ((Extension.edgeAt f o ρ x z).mp edge (not_numeric ρ p x z pos)).2
  exact ⟨p,x,z,hp,((Extension.sat_reading o ρ (Extension.arrival ρ x z) x
    (val ρ Data.zero) (val ρ start) z).mp read).1 tag⟩

private theorem rowAt (p z : M) (hp : sat (ext p ρ) (first path))
    (pos : sat (ext p (ext z ρ)) positive) (tag : sat (ext z ρ) truthTag)
    (y : M) (seen : sat (observation ρ y z) visit) :
    oldEdge f o ρ y z ↔ prior f o ρ y := by
  let d := data f o
  have read : sat (observation ρ y z) (reading o) :=
    (Extension.sat_reading o ρ (Extension.arrival ρ y z) y
      (val ρ Data.zero) (val ρ start) z).mpr ⟨fun _ => seen,fun no => (no tag).elim⟩
  constructor
  · intro h
    have range := ((Extension.edgeAt f o ρ y z).mp h (not_numeric ρ p y z pos)).1
    obtain ⟨i,hi,b⟩ := (d.range_spec ρ y z).mp range
    have e := G.UnitPA.positive_unique ρ p i z pos hi
    subst i
    exact (d.old_spec ρ y).mpr ⟨p,hp,b⟩
  · intro h
    obtain ⟨i,hi,b⟩ := (d.old_spec ρ y).mp h
    have e := unique_first path ρ p i hp hi
    subst i
    exact (Extension.edgeAt f o ρ y z).mpr
      (fun _ => ⟨(d.range_spec ρ y z).mpr ⟨p,pos,b⟩,read⟩)

/-- The last coordinate is chosen independently of the checked cut.
The same replacement works simultaneously for every row argument. -/
theorem replacement (law : sat ρ (q f o).law)
    (rows : G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ))) :
    ∃ w, prior f o ρ w ∧ ∀ y, oldEdge f o ρ y w ↔ prior f o ρ y := by
  obtain ⟨p,x,z,hp,seen⟩ := selected f o ρ law
  have strict := TagMarker.strict f o ρ p hp rows
  obtain ⟨_,l,u,v,P,_,_,move⟩ := LW.visitData (observation ρ x z) seen
  let rest := fun _ : Fin 5 => (num 0 : M)
  let c : Fin 7 → M := ext p (ext l rest)
  let d := A.Model.pack c
  let body := pair (num 0) (pair (ρ 3) (pair u (pair v P)))
  let w := LW.address d (ρ 3) u v P
  have old : prior f o ρ w := (TagFresh.oldAt f o ρ p hp c body).mpr strict
  have got : Gets d (num 1) l := gets_pack c 1
  have pos : sat (ext p (ext w ρ)) positive :=
    (positive_spec ρ p w).mpr ⟨A.Model.pack (ext l rest),body,rfl⟩
  have tag : sat (ext w ρ) truthTag :=
    LW.addressTag (ρ := ρ) (z := w) (c := d) (u := u) (v := v) (p := P) rfl
  refine ⟨w,old,fun y => rowAt f o ρ p w hp pos tag y ?_⟩
  exact move d got (observation ρ y w) rfl rfl rfl

theorem universal (law : sat ρ (q f o).law)
    (rows : G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ))) :
    ∃ z, prior f o ρ z ∧ ∀ x, prior f o ρ x → oldEdge f o ρ x z := by
  obtain ⟨z,hz,row⟩ := replacement f o ρ law rows
  exact ⟨z,hz,fun x => (row x).mpr⟩

theorem incompatible (law : sat ρ (q f o).law)
    (rows : G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ)))
    (sep : Interface.RawTenSeparation (TagTest.rel (prior f o ρ) (oldEdge f o ρ))) :
    False := by
  obtain ⟨z,hz,row⟩ := universal f o ρ law rows
  exact Interface.noUniversal rows sep ⟨z,hz⟩ (fun x => row x.val x.property)

/-- The obstruction applies to the ten requested addresses on this
component. It does not require the stronger arithmetic cut law. -/
theorem noRequests (law : sat ρ (q f o).law)
    (rows : G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ))) :
    ¬ TagTest.Requests (data f o).old (data f o).edge ρ (prior f o ρ) (oldEdge f o ρ) := by
  intro req
  have fits : TagTest.Fits (data f o).old (data f o).edge ρ (prior f o ρ) (oldEdge f o ρ) :=
    ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  exact incompatible f o ρ law rows (TagTest.ten fits req)

#print axioms replacement
#print axioms universal
#print axioms incompatible
#print axioms noRequests
end LTF.TOP2.TagTruth
