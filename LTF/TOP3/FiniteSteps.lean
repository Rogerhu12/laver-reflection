import LTF.TOP3.FiniteRestrict
import LTF.TOP3.CriticalRows

/-!
Read the ordinal predicate at the ambient cut while keeping the
subrow at the bottom. This avoids separating arbitrary formulas at
either level. It uses the same ordinal test as the rank argument.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G (Level W)
open LTF.B.ArithGraph (Entry)
open LTF.TOP3.Unit (Steps Slice)
variable {M : Type} [Ops M] [IsPA M] {A : Family M} {m t : M}
  {a : I.Levels} {ρ : Fin 8 → M} {L : Level (A.rel t)} {R : Reading a ρ L.mem}
  {e : L.World}

theorem Catalog.ordinalName (C : A.Catalog t) (L : Level (A.rel t)) (X : L.World) :
    A.NamedAt t (L.Pull (G.Ordinal L.mem)) := by
  have n := Listed.pull (p := ordinalTest) L (C.stage .ordinal) (fun _ => X)
  intro a
  obtain ⟨q,d⟩ := n a
  refine ⟨q,fun x g => (d x g).trans ?_⟩
  unfold Level.Pull
  apply exists_congr
  intro h
  exact TOP2.holds_ordinal (m := 1)
    (θ := B.Fm.setAt (fun _ => X) 0 (L.cls x h)) 0

theorem Catalog.ordinalSlice (C : A.Catalog t) (D : A.Presents L R) (rise : A.Rises t) :
    Slice R (A.cut (num 0)) := by
  intro b old typed
  obtain ⟨X,bx⟩ := (R.typed b).mp typed
  obtain ⟨bt,_⟩ := (D.linked b X).mp bx
  let B : A.Tag t := ⟨b,bt⟩
  obtain ⟨z,lo,k⟩ := C.trim rise (zero_le t) (C.ordinalName L X) B old
  have hz : W (A.rel t) z := by
    apply W.up
    intro x g
    obtain ⟨u,_⟩ := ((k x).mp g).2
    exact u
  refine ⟨z.val,lo,(D.typed _).mpr ⟨z.property,hz⟩,?_⟩
  intro w Y wy
  obtain ⟨h,g,rfl⟩ := (D.linked w Y).mp wy
  exact ((D.edgeAt _ z.property w).trans (k ⟨w,h⟩)).trans
    (and_congr (D.edgeAt b bt w).symm ⟨fun ⟨_,o⟩ => o,fun o => ⟨g,o⟩⟩)

def Orbit.stepsAt (O : A.Orbit m t) (D : A.Presents L R)
    (C : A.Catalog t)
    (graph : ∀ x, A.cut (S m) x → ∀ X Y, R.link x X → R.link (A.h x) Y → Entry L.mem e X Y) :
    Steps R m e where
  low := A.cut
  known := A.dc
  down := fun x y old edge => A.down y x old ((D.edgeAt x
    (A.embed O.rise (zero_le t) (le_refl t) ⟨x,old⟩).property y).mp edge)
  slice := C.ordinalSlice D O.rise
  start := O.toFilters.start D
  next := by
    intro i hi x old u
    have si : le (S i) (S m) := succ_le_of_lt (lt_succ.mpr hi)
    have os : le (S m) t := le_of_lt (lt_of_lt_of_le (lt_succ_self _) O.bound)
    have first := A.inclAt O.rise si (le_of_lt (lt_of_le_of_lt os (lt_succ_self _))) x old
    obtain ⟨mid,v⟩ := O.rowStep D hi old u
    exact ⟨A.h x,v,fun _ => mid,graph x first _ _ (u.names R) (v.names R)⟩

#print axioms Catalog.ordinalSlice
#print axioms Orbit.stepsAt
end LTF.TOP3.Offset.Family
