import LTF.DESCENT.Action
import LTF.TOP3.OffsetFinish

/-! Feed the verified raw TOP construction into the critical-sequence
proof. The map and its source and target come from the output labels
of the one system at the internal height m+3. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
open LTF.TOP3.Offset.Family (src dst top)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}
  (C : Offset.System D ρ)

def TopTests := C.raw.RankTests (top (ρ 0))

theorem topMotion (tests : TopTests C) {w : World M C.level.World}
    (k : w.NumberOps) (rel : w.mem = C.level.mem)
    (link : ∀ {d x}, C.read.link d x → w.read d = x) :
    Nonempty (k.Motion (ρ 0)) := by
  obtain ⟨V,W,e,sc,tc,name,_,maps,move,graph⟩ :=
    C.raw.output (ρ 0) C.level C.fits.guard C.recipe
  have order := (tc V).mpr name
  obtain ⟨l,t,left,right,above,lower,s,r⟩ := C.ofSubset tests V W sc tc order
  have presentation := Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  have steps : Unit.Steps C.read (ρ 0) e :=
    C.recipe.orbit.prefixOf.steps presentation C.recipe.highSeparation graph
  have put := Critical.adjoin (TOP2.Quotient.rows C.level C.recipe.highCuts)
  exact motionOfSteps k rel link left right above lower s r maps move put steps

end LTF.DESCENT
