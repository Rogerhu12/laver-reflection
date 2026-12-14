import LTF.TOP2.TagLevel
import LTF.LW.Visit

/-!
# Two composite names with the same primitive observations

The two names have the same cell and the same primitive edge mask.
Only the mask selecting ranges varies. It does not enter the level
test or any primitive guard. The actual visit at the answer time
is compared using the checked visit data.
-/
namespace LTF.TOP2.TagTwins
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data numeric numeric_spec)
open LTF.G.UnitPA.Coded (data sat_cell visit start reading)
open LTF.TOP2.Intersections (code)
open LTF.TOP2.TagLevel (Active Native Level reader)

variable {M : Type} [Ops M] [IsPA M]

private theorem firstMask {m t b r i u c v : M} (e : code m t b r = code i u c v) :
    b = c :=
  (pair_inj (pair_inj (pair_inj e).2).2).1

private theorem moveLevel (U : M → Prop) (k m t b r s : M)
    (h : Level U k (code m t b r)) : Level U k (code m t b s) := by
  rcases h with ⟨no,_⟩|⟨i,u,c,v,z,e,hit,hz,small⟩
  · apply Or.inl
    constructor
    · rintro ⟨i,u,c,v,z,e,hit,hz⟩
      have eq := firstMask e
      exact no ⟨m,t,b,r,z,rfl,eq.symm ▸ hit,hz⟩
    · intro i u j e
      have conflict : (num 1 : M) = num 2 := (pair_inj (pair_inj e).2).1
      exact ((by decide : (1 : Nat) ≠ 2) (num_inj.mp conflict)).elim
  · have eq := firstMask e
    exact .inr ⟨m,t,b,s,z,rfl,eq.symm ▸ hit,hz,small⟩

theorem level (U : M → Prop) (k m t b r s : M) :
    Level U k (code m t b r) ↔ Level U k (code m t b s) :=
  ⟨moveLevel U k m t b r s,moveLevel U k m t b s r⟩

theorem numericAt (ρ : Fin 8 → M) (m t b r s z : M) :
    sat (ext (code m t b r) (ext z ρ)) numeric ↔
      sat (ext (code m t b s) (ext z ρ)) numeric := by
  have none (v : M) : ¬ sat (ext (code m t b v) (ext z ρ)) numeric := by
    intro h
    obtain ⟨_,_,e,_⟩ := (numeric_spec ..).mp h
    have bound := pair_pos m t
    rw [(pair_inj e).1] at bound
    exact lt_irrefl _ bound
  exact iff_of_false (none r) (none s)

theorem rangeAt (f : Form 10) (ρ : Fin 8 → M) (m t b r s z : M) :
    sat (ext (code m t b r) (ext z ρ)) (data f reader).range ↔
      sat (ext (code m t b s) (ext z ρ)) (data f reader).range := by
  rw [(data f reader).range_spec,(data f reader).range_spec]
  apply exists_congr
  intro p
  refine and_congr Iff.rfl ?_
  have cell (v : M) := sat_cell (ext (code m t b v) (ext p ρ)) (.var 0) (.var 1)
    (pair m t) (pair (num 1) (pair b v)) rfl
  exact (cell r).trans (cell s).symm

private def atAnswer (ρ : Fin 8 → M) (x z : M) :=
  Extension.slots ρ (Extension.arrival ρ x z) x (val ρ Data.zero) (val ρ start) z

private theorem visitMove (ρ : Fin 8 → M) (z x y : M) (seen : sat (atAnswer ρ x z) visit) :
    sat (atAnswer ρ y z) visit := by
  obtain ⟨c,_,_,_,_,eq,got,move⟩ := LW.visitData (atAnswer ρ x z) seen
  exact move c got (atAnswer ρ y z) rfl rfl eq

private theorem readerAt (f : Form 10) (ρ : Fin 8 → M) (m t b r s z : M) :
    sat (atAnswer ρ (code m t b r) z) reader ↔
      sat (atAnswer ρ (code m t b s) z) reader := by
  unfold atAnswer
  rw [TagLevel.readerAt f,TagLevel.readerAt f]
  apply exists_congr
  intro i
  apply exists_congr
  intro u
  apply exists_congr
  intro k
  exact and_congr Iff.rfl (level _ k m t b r s)

private theorem readAt (f : Form 10) (ρ : Fin 8 → M) (m t b r s z : M) :
    sat (atAnswer ρ (code m t b r) z) (reading reader) ↔
      sat (atAnswer ρ (code m t b s) z) (reading reader) := by
  unfold atAnswer
  rw [Extension.sat_reading,Extension.sat_reading]
  exact and_congr
    (imp_congr Iff.rfl ⟨visitMove ρ z (code m t b r) (code m t b s),
      visitMove ρ z (code m t b s) (code m t b r)⟩)
    (imp_congr Iff.rfl (readerAt f ρ m t b r s z))

theorem edgeAt (f : Form 10) (ρ : Fin 8 → M) (m t b r s z : M) :
    GuardCut.edge f reader ρ (code m t b r) z ↔
      GuardCut.edge f reader ρ (code m t b s) z := by
  unfold GuardCut.edge
  rw [Guard.edgeAt,Guard.edgeAt,Extension.edgeAt,Extension.edgeAt]
  have nums := not_congr (numericAt ρ m t b r s z)
  exact and_congr
    (imp_congr nums (and_congr (rangeAt f ρ m t b r s z) (readAt f ρ m t b r s z)))
    (imp_congr nums Iff.rfl)

#print axioms level
#print axioms numericAt
#print axioms rangeAt
#print axioms edgeAt
end LTF.TOP2.TagTwins
