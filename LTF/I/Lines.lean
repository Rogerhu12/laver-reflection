import LTF.I.Consequence
import LTF.I.Selection
import LTF.G.PA
import LTF.A.Interpret

/-! The list is stored most recent line first. Induct on *suffix
codes*: every reference into the older tape has smaller code. Only
suffixes of this very proof d impose a satisfaction obligation. -/
namespace LTF.I
open Laver.Arith
open F.Internal
open A.Model

/-- Keep the selected list, trial and accepted b,a,d. Do not need LT
or the family of failing trials in the line interpretation. -/
def Plan.localCtx (p : Plan) : Context 6 :=
  [p.schedule.values, (datum.finalAt p.schedule.diagram).lift,
    datum.accepted.lift.lift.lift]

theorem Plan.localToList (p : Plan) {f : Form 6} (h : Proof p.localCtx f) :
    Proof p.schedule.atList f := by
  apply h.weak
  intro a ha
  simp only [Plan.localCtx, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ (.head _)))

namespace Lines
variable {n : Nat} {M : Type} [Ops M]

/-- t,z,r,i,d,a,b. The index of the suffix is existential. -/
def suffix : Form 7 :=
  .ex (A.Outer.suffix (.var 5) (.var 0) (.var 1))

/-- The free slots of truth are q,z,r,i,d,a,b. -/
def valid (truth : Form 7) : Form 7 :=
  .imp suffix (.all (.imp (B.prfAt (.var 1) (.var 0)) (skip truth)))

/-- At least one checked conclusion of this suffix exists. -/
def active : Form 7 :=
  .and suffix (.ex (B.prfAt (.var 1) (.var 0)))

/-- Recover the same translation witnesses as in the accepted instance.
Truth here is an auxiliary bottom-level interpretation of the set sentence. -/
def interpreted (truth : Form 7) : Form 6 :=
  .ex (.ex (.and (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1))
    (.and (A.Outer.bin fixedBackend.translate (.var 1) (.var 0)) (skip truth))))

theorem below_iff (ρ : Fin n → M) (x : M) (a : Form (n+1)) :
    sat (ext x ρ) (Code.below a) ↔ ∀ y, lt y x → sat (ext y ρ) a := by
  simp only [Code.below, sat, sat_skip, val]
  rfl

theorem base (Γ : Context n) (a : Form (n+1)) :
    Proof Γ ((Code.below a).inst (.num 0)) := by
  rw [Code.below_zero]
  exact .gen (.intro (.reductio (q := .lt (.var 0) (.num 0))
    ((Proof.here _ _).more _) (A.Outer.ltZ _)))

theorem append (Γ : Context n) (a : Form (n+1)) :
    Proof (Code.below a :: raiseCtx Γ) (.imp a ((Code.below a).sub (succSub n))) := by
  rw [Code.below_succ]
  have old := Proof.here (Code.below a) (raiseCtx Γ)
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  refine A.Outer.ltSplit (s := .var 0) (t := .var 1) (.here _ _) ?_ ?_
  · exact (((old.more a).fresh.more _).more _).mp (.here _ _)
  · exact Code.swap a (.here _ _) (((A.Outer.wk (Proof.here a _)).more _).more _)

theorem all_valid {Γ : Context 6} {truth : Form 7}
    (h : Proof Γ (.all (Code.below (valid truth)))) : Proof Γ (.all (valid truth)) := by
  apply consequence
  intro M _ _ ρ g t
  exact (below_iff ρ (S t) _).mp (soundCtx h ρ g (S t)) t (lt_succ_self _)

theorem binary (ρ : Fin n → M) (p : Form 2) (a b : Term n) :
    sat ρ (A.Outer.bin p a b) ↔ sat (ext (val ρ a) (ext (val ρ b) Fin.elim0)) p := by
  rw [A.Outer.bin, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  | ⟨j+2,hj⟩ => omega

theorem ternary (ρ : Fin n → M) (p : Form 3) (a b c : Term n) :
    sat ρ (A.Outer.tri p a b c) ↔
      sat (ext (val ρ a) (ext (val ρ b) (ext (val ρ c) Fin.elim0))) p := by
  rw [A.Outer.tri, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  | ⟨j+3,hj⟩ => omega

theorem prf (ρ : Fin n → M) (d q : Term n) :
    sat ρ (B.prfAt d q) ↔ sat (ext (val ρ d) (ext (val ρ q) Fin.elim0)) B.prfTE := by
  have h := binary ρ B.prfTE d q
  rw [A.Outer.bin, B.prfTE_sub] at h
  exact h

private theorem last (truth : Form 7) (ρ : Fin 6 → M) [IsPA M]
    (h : sat ρ (.all (valid truth)))
    (a : sat ρ datum.accepted.lift.lift.lift) :
    sat ρ (interpreted truth) := by
  have e : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2)
      (ext (ρ 3) (ext (ρ 4) (ext (ρ 5) Fin.elim0))))) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
    | ⟨j+6,hj⟩ => omega
  rw [e, sat_lift, sat_lift, sat_lift, F.Internal.Triple.accepted, sat_and] at a
  let ρ₀ := ext (ρ 3) (ext (ρ 4) (ext (ρ 5) Fin.elim0))
  have acc : sat ρ₀ (A.Outer.checked fixedBackend (.var 2) (.var 1) (.var 0)) := a.2
  have use := h (ρ 3)
  rw [valid, sat] at use
  have same : sat (ext (ρ 3) ρ) suffix := by
    rw [suffix, sat_ex]
    exact ⟨num 0, (sat_suffix ..).mpr (drops_start _)⟩
  rw [A.Outer.checked, sat_ex] at acc
  obtain ⟨u,hu⟩ := acc
  rw [sat_ex] at hu
  obtain ⟨q,hq⟩ := hu
  rw [sat_and, sat_and] at hq
  have chk := hq.2.2
  rw [binary] at chk
  have read := use same q
  rw [sat, sat_skip] at read
  have head : sat (ext q ρ) truth := by
    apply read
    rw [prf]
    exact chk
  rw [interpreted, sat_ex]
  refine ⟨u, (sat_ex ..).mpr ⟨q, (sat_and ..).mpr ⟨?_, (sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · have has := hq.1
    rw [A.Outer.instanceGraph, ternary] at has ⊢
    exact has
  · have has := hq.2.1
    rw [binary] at has ⊢
    exact has
  · exact (sat_skip ..).mpr head

theorem conclude {p : Plan} {truth : Form 7}
    (h : Proof p.localCtx (.all (Code.below (valid truth)))) :
    Proof p.localCtx (interpreted truth) := by
  apply consequence
  intro M _ _ ρ g
  exact last truth ρ (soundCtx (all_valid h) ρ g) (g _ (.tail _ (.tail _ (.head _))))

end Lines
end LTF.I
