import LTF.DESCENT.InitialZF
import LTF.DESCENT.Travel

/-! One offset system provides both the set of old objects and
all higher separation operations on represented tests. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
open LTF.TOP3.Offset.Family (src dst top)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}
  (C : Offset.System D ρ)

open LTF.LA2.Checker (WF)

theorem cutAtZero : ∃ b, C.Cut (num 0) b := by
  have d := Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  obtain ⟨x,_,h⟩ := C.recipe.orbit.toFilters.start d
  exact ⟨h.obj C.read,h.member C.read⟩

theorem lowerCut {b : C.level.World} (row : C.Cut (num 0) b) :
    G.Closed C.level.mem b ∧ Stage.Full C.level.mem b := by
  have d := Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  exact ⟨C.recipe.orbit.toFilters.closed d (zero_le _) row,
    C.recipe.subset d (zero_le _) row⟩

variable (U : World M C.level.World)

def LocalTests :=
  ∀ p e i, WF p → C.raw.NamedAt (top (ρ 0)) (C.level.Pull (U.atSlot p e i))

def MovingTests (b : C.level.World) :=
  ∀ p e i, WF p → (∀ k, C.level.mem (U.value e k) b) →
    ∃ Q, Travel C.raw (top (ρ 0)) Q ∧
      ∀ x : C.raw.Tag (top (ρ 0)),
        Q (top (ρ 0)) x.val ↔ C.level.Pull (U.atSlot p e i) x

theorem ambient (rel : U.mem = C.level.mem) (tests : LocalTests C U) :
    Ambient U := by
  constructor
  · rw [rel]
    exact fun _ _ h => C.level.extensional h
  · rw [rel]
    exact C.level.insertOne
  · rw [rel]
    exact TOP2.Quotient.foundation C.level C.recipe.highCuts
  intro P data
  obtain ⟨p,e,i,w,atSlot⟩ := data
  have eq : U.atSlot p e i = P := funext fun x => propext (atSlot x)
  rw [rel,← eq]
  exact C.level.separate (C.raw.sliceAt C.recipe.highRows (tests _ _ _ w))

theorem witnessAtZero {b : C.level.World} (row : C.Cut (num 0) b)
    (moves : MovingTests C U b) {p e i : M}
    (wf : WF p) (old : ∀ k, C.level.mem (U.value e k) b)
    (hit : ∃ y, U.atSlot p e i y) :
    ∃ x, C.level.mem x b ∧ U.atSlot p e i x := by
  obtain ⟨Q,r,f⟩ := moves _ _ i wf old
  obtain ⟨y,hy⟩ := hit
  obtain ⟨v,hv,rfl⟩ := C.level.rep y
  obtain ⟨x,low,hx,kx⟩ := r.reflect C.recipe.orbit.rise
    ⟨v.val,v.property,(f v).mpr ⟨hv,hy⟩⟩
  obtain ⟨g,hg⟩ := (f ⟨x,hx⟩).mp kx
  have d := Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  exact ⟨_,(row _).mpr ⟨x,low,(d.linked _ _).mpr ⟨hx,g,rfl⟩⟩,hg⟩

end LTF.DESCENT
