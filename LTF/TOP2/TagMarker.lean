import LTF.TOP2.TagCut

/-!
# Positivity of the actual path marker from one old singleton

Purely numeric parents have initial segments as rows. An old parent
whose old row is a singleton containing the number one therefore has
a positive cell. The actual seventh coordinate of that cell witnesses
strict positivity of the first marker.
-/
namespace LTF.TOP2.TagMarker
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data first unique_first numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (data path sat_cell number_below)
open LTF.TOP2.TagCut (prior oldEdge)

variable {M : Type} [Ops M] [IsPA M]
variable (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (p : M)

theorem number (hp : sat (ext p ρ) (first path)) (v : M) :
    prior f o ρ (pair (num 0) v) :=
  ((data f o).old_spec ρ _).mpr ⟨p,hp,
    number_below (ext (pair (num 0) v) (ext p ρ)) (.var 0) (.var 1) v rfl⟩

/-- Any old row containing some label but omitting the number zero
already forces strict positivity. The contained label may be raw. -/
theorem ofGap (hp : sat (ext p ρ) (first path)) {x z : M}
    (hz : prior f o ρ z) (hit : oldEdge f o ρ x z)
    (gap : ¬ oldEdge f o ρ (pair (num 0) (num 0)) z) : lt (num 0) p := by
  let d := data f o
  have no : ¬ sat (ext x (ext z ρ)) numeric := by
    intro h
    obtain ⟨u,v,_,e,uv⟩ := (numeric_spec ρ x z).mp h
    have hzero := (numeric_spec ρ (pair (num 0) (num 0)) z).mpr
      ⟨num 0,v,rfl,e,lt_of_le_of_lt (zero_le u) uv⟩
    apply gap
    change sat (ext (pair (num 0) (num 0)) (ext z ρ)) d.edge
    rw [Data.edge,sat,sat]
    exact fun miss => (miss hzero).elim
  change sat (ext x (ext z ρ)) d.edge at hit
  rw [Data.edge,sat,sat,d.apply_args] at hit
  have range := d.answer_domain ρ _ _ x z (hit no)
  obtain ⟨i,tag,_⟩ := (d.range_spec ρ x z).mp range
  obtain ⟨tail,payload,label⟩ := (positive_spec ρ i z).mp tag
  obtain ⟨j,hj,below⟩ := (d.old_spec ρ z).mp hz
  have e := unique_first path ρ p j hp hj
  subst j
  have nz : pair i tail ≠ num 0 := by
    intro bad
    have pos := pair_pos i tail
    rw [bad] at pos
    exact lt_irrefl _ pos
  obtain ⟨t,_,small⟩ := (sat_cell (ext z (ext p ρ)) (.var 0) (.var 1)
    (pair i tail) payload label).mp below nz
  exact lt_of_le_of_lt (zero_le t) small

theorem strict (hp : sat (ext p ρ) (first path))
    (rows : G.Rows (TagTest.rel (prior f o ρ) (oldEdge f o ρ))) : lt (num 0) p := by
  let numTag (v : M) : TagTest.Tag (prior f o ρ) :=
    ⟨pair (num 0) v,number f o ρ p hp v⟩
  let one := numTag (num 1)
  let zero := numTag (num 0)
  obtain ⟨z,single⟩ := rows.two one one
  apply ofGap f o ρ p hp (x := one.val) (z := z.val) z.property
    ((single one).mpr (.inl rfl))
  intro edge
  have same : zero = one := Or.elim ((single zero).mp edge) id id
  have raw : pair (num 0 : M) (num 0) = pair (num 0) (num 1) := congrArg Subtype.val same
  have eq := (pair_inj raw).2
  have less : lt (num 0 : M) (num 1) := zero_lt_one
  rw [eq] at less
  exact lt_irrefl _ less

#print axioms number
#print axioms ofGap
#print axioms strict
end LTF.TOP2.TagMarker
