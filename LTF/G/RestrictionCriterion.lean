import LTF.G.RestrictionHistory

/-! Detect the empty-window boundary inside PA. This uses the original
copy graph. The row witness must be an E descriptor. A bare existential
over unrestricted labels would lose the necessary direction. -/
namespace LTF.G.Restriction
open Laver.Arith
open Laver.Arith.Term (var)
open LTF.A.Model
open LTF.E.Coded (restriction)
open LTF.F.Internal (skip)

variable {n : Nat}

/-- Internal least witness, by induction on the formula saying that
the open initial segment contains no witness. -/
theorem leastPath (Γ : Context n) (p : Form (n+1)) :
    Proof Γ (.imp (.ex p) (.ex (UnitPA.first p))) := by
  apply I.consequence
  intro M ops pa ρ _ h
  obtain ⟨x,hx⟩ := (sat_ex ..).mp h
  apply (sat_ex ..).mpr
  apply Classical.byContradiction
  intro bad
  let q : Form (n+1) := .all (.imp (.lt (var 0) (var 1)) (.neg (skip p)))
  have spec (t : M) : sat (ext t ρ) q ↔ ∀ y, lt y t → ¬ sat (ext y ρ) p := by
    simp only [q, sat, val, I.sat_skip] <;> rfl
  have ax := IsPA.ax (.induction q) ρ
  rw [sat,sat_inst,sat,sat] at ax
  have base : sat (ext (num 0) ρ) q :=
    (spec _).mpr fun y hy => (not_lt_of_le (zero_le y) hy).elim
  have step : ∀ t, sat (ext t ρ) q → sat (ext t ρ) (q.sub (Laver.Arith.succSub n)) := by
    intro t ht
    rw [sat_sub]
    have e : (fun i => val (ext t ρ) (Laver.Arith.succSub n i)) = ext (S t) ρ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [e,spec]
    intro y hy yp
    rcases lt_succ.mp hy with small|eq
    · exact (spec t).mp ht y small yp
    · subst y
      exact bad ⟨t,(UnitPA.first_spec ..).mpr ⟨yp,(spec t).mp ht⟩⟩
  exact (spec (S x)).mp (ax base step (S x)) x (lt_succ_self x) hx

def hasPath : Form 8 := .ex UnitPA.Coded.path

variable (lower upper : Form 9) (sim outside : Form 10)

/-- A path supplies a concrete numeric label even when its marker is
zero. If there is no path, every old-label test fails. -/
theorem fullRowTest {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) (Z : M)
    (hz : sat (ext Z ρ) restriction.record) :
    sat (ext Z ρ) (rowEq (fullLevels lower upper sim outside)) ↔
      (sat ρ hasPath → sat (ext Z ρ) found) := by
  rw [rowEq_iff]
  have point (y : M) : sat (ext y (ext Z ρ)) (edge outside) ↔
      sat (ext y ρ) original.old ∧ sat (ext Z ρ) found := by
    have h := (sat_lift (ext Z ρ) y restriction.record).mpr hz
    rw [edge, sat_and]
    refine Iff.trans (b := sat (ext y (ext Z ρ)) (.and cutZ found.lift))
      ⟨fun e => e.1 h, fun e => ⟨fun _ => e, fun nh => (nh h).elim⟩⟩ ?_
    rw [sat_and, sat_lift, cut_iff ρ Z y hz]
  constructor
  · intro row live
    have minPath := sound (leastPath [] UnitPA.Coded.path) ρ live
    obtain ⟨p,hp⟩ := (sat_ex ..).mp minPath
    let y : M := pair (num 0) (num 0)
    have old : sat (ext y ρ) original.old := by
      apply (original.old_spec ..).mpr
      refine ⟨p,hp,?_⟩
      exact UnitPA.Coded.number_below (ext y (ext p ρ)) (var 0) (var 1) (num 0) rfl
    exact ((point y).mp ((row y).mpr ⟨y,(original.copy_spec ..).mpr ⟨old,rfl⟩⟩)).2
  · intro read y
    change sat _ (edge outside) ↔ ∃ x, sat (ext x (ext y ρ)) original.copy
    rw [point]
    constructor
    · exact fun h => ⟨y,(original.copy_spec ..).mpr ⟨h.1,rfl⟩⟩
    · rintro ⟨x,h⟩
      obtain ⟨b,eq⟩ := (original.copy_spec ρ x y).mp h
      subst x
      obtain ⟨p,hp,_⟩ := (original.old_spec ρ y).mp b
      have path := ((UnitPA.first_spec ..).mp hp).1
      exact ⟨b,read ((sat_ex ..).mpr ⟨p,path⟩)⟩

theorem criterion (Γ : Context 8) :
    Proof Γ (.all (.imp restriction.record
      (.iff (rowEq (fullLevels lower upper sim outside)) (.imp hasPath.lift found)))) := by
  apply I.consequence
  intro M _ _ ρ _ Z hz
  rw [sat_iff]
  change _ ↔ (sat (ext Z ρ) hasPath.lift → sat (ext Z ρ) found)
  rw [sat_lift]
  exact fullRowTest lower upper sim outside ρ Z hz

/-- Keep both implications in PA. With a path, the strong certificate
forces the actual E scope. No path or time assumption is inserted. -/
theorem windowTest {Γ : Context 8} (dom : restriction.Domain Γ) :
    Proof (restriction.law :: Γ) (.iff
      (certificate (fullLevels lower upper sim outside)) (.imp hasPath available)) := by
  apply Proof.pair
  · apply I.consequence
    intro M _ _ ρ _ h hp
    rw [certificate, sat_ex] at h
    obtain ⟨Z,t⟩ := h
    simp only [sat_and] at t
    have success := (fullRowTest lower upper sim outside ρ Z t.1).mp t.2.2.2.2 hp
    obtain ⟨k,hk⟩ := (sat_ex ..).mp success
    exact (sat_ex ..).mpr ⟨k,(I.sat_skip ρ Z k permitted).mp ((sat_and ..).mp hk).1⟩
  · apply I.consequence
    intro M _ _ ρ ctx necessary
    have h := soundCtx (same_record dom lower upper sim outside) ρ ctx
    rw [certificate,sat_ex] at h ⊢
    obtain ⟨Z,t⟩ := h
    simp only [sat_and] at t ⊢
    refine ⟨Z,t.1,t.2.1,t.2.2.1,t.2.2.2.1,?_⟩
    apply (fullRowTest lower upper sim outside ρ Z t.1).mpr
    intro hp
    obtain ⟨k,hk⟩ := (sat_ex ..).mp (necessary hp)
    have ok := (I.sat_skip ρ Z k permitted).mpr hk
    exact (sat_ex ..).mpr ⟨k,(sat_and ..).mpr ⟨ok,t.2.2.2.1 k ok⟩⟩

#check criterion
#check windowTest
#print axioms leastPath
#print axioms criterion
#print axioms windowTest

end LTF.G.Restriction
