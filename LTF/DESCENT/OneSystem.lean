import LTF.DESCENT.Part
import LTF.DESCENT.OffsetCuts

/-! All rows on a tape, including both clipped parts of every splice,
are interpreted on the bottom cut of the same offset system.
No lower naming, lower satisfaction predicate, or stages are inputs. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3 LTF.TOP3.Offset
open LTF.TOP3.Offset.Family (src dst top)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}
  (C : Offset.System D ρ)

open LTF.LA2.Checker (WF)

def FromZero (x : C.level.World) :=
  ∃ a, C.raw.cut (num 0) a ∧ C.read.link a x

structure Prepared (U : World M C.level.World) : Prop where
  rel : U.mem = C.level.mem
  link : ∀ {a x}, C.read.link a x → U.read a = x
  base : FromZero C (U.read (num 1))
  localTests : LocalTests C U
  moving : ∀ p e i, WF p → (∀ k, FromZero C (U.value e k)) →
    ∃ Q, Travel C.raw (top (ρ 0)) Q ∧
      ∀ x : C.raw.Tag (top (ρ 0)),
        Q (top (ρ 0)) x.val ↔ C.level.Pull (U.atSlot p e i) x

namespace Prepared
variable {C} {U : World M C.level.World} (data : Prepared C U)
include data

theorem oldWitnesses {b : C.level.World} (row : C.Cut (num 0) b) :
    Witnesses U (Subtype.val : U.Part b → C.level.World) := by
  intro p e i wf old hit
  have moves : MovingTests C U b := by
    intro a f j h prev
    exact data.moving _ _ _ h fun k => (row _).mp (prev k)
  have oldAt (k : M) : C.level.mem (U.value e k) b := by
    obtain ⟨x,hx⟩ := old k
    rw [← hx,← data.rel]
    exact x.property
  obtain ⟨x,hx,t⟩ := witnessAtZero C U row moves wf oldAt hit
  rw [← data.rel] at hx
  exact ⟨⟨x,hx⟩,t⟩

theorem checked {d q : M} (covers : ∀ n, Uses d n → le n (ρ 0))
    (present : (∃ n, Uses d n) → Uses d (ρ 0))
    (rank : Uses d (ρ 0) → TopTests C)
    (ok : I.References.Checked d q) : U.holds (Repair.code q) (num 0) := by
  obtain ⟨b,row⟩ := cutAtZero C
  obtain ⟨down,full⟩ := lowerCut C row
  have base : U.mem (U.read (num 1)) b := by
    rw [data.rel]
    exact (row _).mpr data.base
  have access := data.oldWitnesses row
  have a := ambient C U data.rel data.localTests
  have dwn : G.Closed U.mem b := by rw [data.rel]; exact down
  have sub : ∀ y, U.mem y b → ∀ z, G.Sub U.mem z y → U.mem z b := by
    rw [data.rel]
    exact full
  let c := U.initial b base access dwn sub
  have valid := c.accepts a covers
    (fun h => topMotion C (rank h) a.numbers data.rel data.link) present ok
  have nil : Related U U (U.clip b) (num 0) (num 0) := by
    intro k
    rw [U.ofLookup (Assignment.nilValue k),U.oldClip b base]
  exact (U.truthAt b nil).mp (valid (num 0))

theorem checkedFormula {d q : M} (peak : Peak d (ρ 0))
    (rank : TopTests C) (ok : I.References.Checked d q) (wf : WF q) :
    U.holds q (num 0) := by
  have h := data.checked peak.2 (fun _ => peak.1) (fun _ => rank) ok
  rwa [Repair.sameCode wf] at h

end Prepared
end LTF.DESCENT
