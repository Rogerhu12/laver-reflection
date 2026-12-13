import LTF.LT3.Collapse
import LTF.Endpoint.Remaining
import LTF.G.Transfer

/-! The two well-foundedness tests at the same H5 slots. Restricting the
edge keeps the empty predecessor of each inhabited row. In particular
the inclusion sequent does not need an assumption of old transitive
covers, or even the existence of an admissible query time. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a source edge oldEdge)
open LTF.L1
open LTF.LT3 (bottom)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def env (k : Nat) (ρ : Fin (8+k) → M) : Fin 8 → M :=
  fun i => ρ (param k i)

omit [Ops M] in
theorem pop (k : Nat) (ρ : Fin (8+k) → M) (x : M) :
    env (k+1) (ext x ρ) = env k ρ := rfl

theorem atUn (k : Nat) (ρ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat ρ (Rows.un k p i) ↔ sat (ext (ρ i) (env k ρ)) p := by
  rw [Rows.un,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> rfl

theorem atRel (k : Nat) (ρ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat ρ (Rows.rel k p i j) ↔ sat (ext (ρ i) (ext (ρ j) (env k ρ))) p := by
  rw [Rows.rel,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun u => ?_) t <;> rfl

def E (ρ : Fin 8 → M) (x s : M) := sat (ext x (ext s ρ)) edge
def O (ρ : Fin 8 → M) (x : M) := sat (ext x ρ) source.old
def L (ρ : Fin 8 → M) (x s : M) := sat (ext x (ext s ρ)) oldEdge

theorem oldAt (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) (Rows.old a) ↔ O ρ x := by
  simp only [Rows.old,sat_ex,atRel 2,pop 0,pop 1]
  change (∃ y, sat (ext y (ext x ρ)) source.copy) ↔ _
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨hy,e⟩ := (source.copy_spec ρ y x).mp h
    subst y
    exact hy
  · exact fun h => ⟨x,(source.copy_spec ρ x x).mpr ⟨h,rfl⟩⟩

theorem restricted (ρ : Fin 8 → M) (x s : M) :
    L ρ x s ↔ O ρ x ∧ O ρ s ∧ E ρ x s := by
  rw [L,oldEdge,sat_and,I.sat_skip,sat_and,sat_lift] <;> rfl

theorem wellAt (f : Form 10) (ρ : Fin 8 → M) (x : M) :
    sat (ext x ρ) (Endpoint.Raw.well f) ↔ G.W (fun v s => sat (ext v (ext s ρ)) f) x := by
  have e : Endpoint.Raw.two = Rows.rel := rfl
  simp only [Endpoint.Raw.well,e,sat,sat_ex,sat_and,atRel 2,atRel 3,atRel 4,
    pop 0,pop 1,pop 2,pop 3] <;> rfl

theorem fallingAt (ρ : Fin 8 → M) (s : M) :
    sat (ext s ρ) (Rows.falling a) ↔ G.Falling (E ρ) s := by
  simp only [Rows.falling,sat,sat_ex,sat_and,atRel 2,atRel 3,pop 0,pop 1,pop 2] <;> rfl

theorem high : Proof (r.qualified q) (Rows.high a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [Rows.high,sat,sat_iff,sat_ex,sat_and,atUn 1,atUn 2,atRel 2,
    pop 0,pop 1,fallingAt]
  exact fun x => wellAt edge ρ x

theorem wf : Proof (r.qualified q) a.upward := Endpoint.upward

variable [IsPA M]

theorem numeralOld (ρ : Fin 8 → M) {x : M} (hx : O ρ x) (u : M) :
    O ρ (pair (num 0) u) := by
  obtain ⟨p,hp,_⟩ := (source.old_spec ρ x).mp hx
  exact (source.old_spec ρ _).mpr ⟨p,hp,G.UnitPA.Coded.number_below
    (ext (pair (num 0) u) (ext p ρ)) (.var 0) (.var 1) u rfl⟩

theorem lowerAt (ρ : Fin 8 → M) (x : M) : sat (ext x ρ) a.lower := by
  apply (wellAt oldEdge ρ x).mpr
  change G.W (L ρ) x
  rintro ⟨s,h,fall⟩
  obtain ⟨ox,os,e⟩ := (restricted ρ x s).mp h
  have hit : L ρ bottom s :=
    (restricted ρ bottom s).mpr ⟨numeralOld ρ ox (num 0),os,LT3.common ρ s x e⟩
  obtain ⟨u,_,hu⟩ := fall bottom hit
  exact LT3.empty ρ u ((restricted ρ u bottom).mp hu).2.2

theorem low : Proof (r.qualified q) (Rows.low a) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [Rows.low,sat,sat_iff,sat_ex,sat_and,atUn 2,atUn 3,atRel 2,
    atRel 3,pop 0,pop 1,pop 2,fallingAt]
  intro x y _
  refine iff_of_true (lowerAt ρ x) ?_
  rintro ⟨s,_,ys,fall⟩
  exact (wellAt edge ρ y).mp (LT3.upper ρ y) ⟨s,ys,fall⟩

/-- Direct derivation, independent of all other open sequents. -/
theorem preserves (Γ : Context 8) : Proof Γ a.preserves := by
  apply I.consequence
  intro N _ _ ρ _
  change sat ρ (.all (.all (.imp (Rows.rel 2 a.copy 1 0)
    (.iff (Rows.un 2 a.lower 1) (Rows.un 2 a.upper 0)))))
  simp only [sat,sat_iff,atUn 2,pop 0,pop 1]
  exact fun x y _ => iff_of_true (lowerAt ρ x) (LT3.upper ρ y)

theorem inc : Proof (r.qualified q) a.preserves := preserves _

#print axioms high
#print axioms low
#print axioms inc
end LTF.LI
