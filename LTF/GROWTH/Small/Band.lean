import LTF.GROWTH.Small.Observed

/-! Values of a marked band. Its two auxiliary tops are retained
while checking the stronger input condition. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Laver.Arith (Term)
open LTF.D.Internal (Band)
open LTF.TOP3.Command (Edge Saved)
variable {N : Nat}

structure Strip (M : Type) where
  p : M
  peak : M
  code : M
  a : M
  b : M
  c : M
  d : M
  e : M
  f : M
  cap : M

def Strip.inc (u : Strip M) :=
  lt u.a u.b ∧ lt u.b u.c ∧ lt u.c u.d ∧ lt u.d u.e ∧ lt u.e u.f

def Strip.digits (u : Strip M) (s : M) :=
  Digit s u.code (num 0) u.a ∧ Digit s u.code (num 1) u.b ∧
    Digit s u.code (num 2) u.c ∧ Digit s u.code (num 3) u.d ∧
    Digit s u.code (num 4) u.e ∧ Digit s u.code (num 5) u.f

def Strip.valid (u : Strip M) (H s c T : M) :=
  lt u.p u.peak ∧ lt u.peak u.a ∧ u.inc ∧ lt u.f u.cap ∧ u.digits s ∧
    Rows H s c u.a u.code T

def stripAt (ρ : Fin N → M) (u : Band N) : Strip M :=
  ⟨val ρ u.p,val ρ u.markTop,val ρ u.U,val ρ u.a,val ρ u.b,val ρ u.c,
    val ρ u.d,val ρ u.e,val ρ u.f,val ρ u.cap⟩

omit [IsPA M] in
theorem satBand (ρ : Fin N → M) (u : Band N) (h b d x : Term N) :
    sat ρ (u.dataF h b d x) ↔ (stripAt ρ u).valid (val ρ h) (val ρ b) (val ρ d) (val ρ x) := by
  simp only [Band.dataF,Band.digits,Band.inc,sat_and,sat_read,satRows,sat,val] <;> rfl

def marked (H x : M) (U V : M → M) : Strip M :=
  ⟨U (num 0),U H,x,V (num 0),V (num 1),V (num 2),V (num 3),V (num 4),V (num 5),V H⟩

theorem markValid {C : Checked.Spec s c} {U V W : M → M}
    (h : lt (num 5) H) (e : Edge C.table (num 0) H U V)
    (f : Edge C.table (num 0) H V W) (b : Saved s H x V) (d : Saved s H y W) :
    (marked H x U V).valid H s c y := by
  have hi : ∀ {i : Nat}, i ≤ 5 → le (num i) H :=
    fun {_} u => le_of_lt (lt_of_le_of_lt (le_of_not_lt (fun z => Nat.not_lt_of_ge u (num_lt.mp z))) h)
  have step {i j : Nat} (a : i < j) (v : j ≤ 5) : lt (V (num i)) (V (num j)) :=
    e.dst.inc (num_lt.mpr a) (hi v)
  exact ⟨e.src.inc (lt_trans (num_lt.mpr (by decide : 0 < 5)) h) (le_refl _),e.sep,
    ⟨step (by decide : 0 < 1) (by decide),step (by decide : 1 < 2) (by decide),
      step (by decide : 2 < 3) (by decide),step (by decide : 3 < 4) (by decide),
      step (by decide : 4 < 5) (by decide)⟩,e.dst.inc h (le_refl _),
    ⟨b _ (zero_le _),b _ (hi (by decide : 1 ≤ 5)),b _ (hi (by decide : 2 ≤ 5)),
      b _ (hi (by decide : 3 ≤ 5)),b _ (hi (by decide : 4 ≤ 5)),b _ (hi (by decide : 5 ≤ 5))⟩,
    rowsOf f b d⟩

#print axioms satBand
#print axioms markValid
end LTF.GROWTH.Small
