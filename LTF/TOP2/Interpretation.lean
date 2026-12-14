import LTF.TOP3.Reading
import LTF.G.World

/-!
# The supplied quotient realizes the shared top-template reading

The general formula and binder interpretation is reused unchanged from
TOP3.Reading, introduced in commit 18324de1f9215aba2698bf28d1e273443d0eed4e.
Here its link relation is constructed from the actual G.Level quotient.
Only the upper-domain and similarity equations remain representation inputs.
-/
namespace LTF.TOP2.Interpretation
open Laver.Arith LTF.A.Model
open LTF.L1
variable {M : Type} [Ops M] {a : I.Levels} {σ : Fin 8 → M}

/-- No language, satisfaction set or transfer conclusion occurs in these
representation equations. They use the given arithmetic level predicates. -/
structure Realization (a : I.Levels) (σ : Fin 8 → M) : Prop where
  level : G.Level (Rows.edge a σ)
  upper : ∀ x, sat (ext x σ) a.upper ↔ G.W (Rows.edge a σ) x
  same : ∀ x y, sat (ext x σ) a.upper → sat (ext y σ) a.upper →
    (sat (ext x (ext y σ)) a.sim ↔ G.Sim (Rows.edge a σ) x y)

namespace Realization
variable (D : Realization a σ)

def label (x : M) (hx : sat (ext x σ) a.upper) : D.level.World :=
  D.level.cls x ((D.upper x).mp hx)

theorem representative (X : D.level.World) :
    ∃ x, ∃ hx : sat (ext x σ) a.upper, D.label x hx = X := by
  obtain ⟨x,hx,e⟩ := D.level.rep X
  exact ⟨x,(D.upper x).mpr hx,e⟩

theorem equality {x y : M} (hx : sat (ext x σ) a.upper)
    (hy : sat (ext y σ) a.upper) :
    sat (ext x (ext y σ)) a.sim ↔ D.label x hx = D.label y hy :=
  (D.same x y hx hy).trans D.level.eq_cls.symm

def reading : TOP3.Reading a σ D.level.mem where
  link d X := ∃ hd : sat (ext d σ) a.upper, D.label d hd = X
  typed d := ⟨fun hd => ⟨D.label d hd,hd,rfl⟩,fun ⟨_,hd,_⟩ => hd⟩
  onto := D.representative
  same := by
    rintro d b x y ⟨hd,rfl⟩ ⟨hb,rfl⟩
    exact D.equality hd hb
  mem := by
    rintro d b x y ⟨hd,rfl⟩ ⟨hb,rfl⟩
    constructor
    · rintro ⟨w,edge,hw,e⟩
      exact D.level.mem_cls.mpr ⟨w,(D.upper w).mp hw,edge,e⟩
    · intro h
      obtain ⟨w,hw,edge,e⟩ := D.level.mem_cls.mp h
      exact ⟨w,edge,(D.upper w).mpr hw,e⟩

end Realization
#print axioms Realization.reading
end LTF.TOP2.Interpretation
