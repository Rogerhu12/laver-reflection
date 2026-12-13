import LTF.LW.Bottom
import LTF.L1.Top

/-! Derive the timing requirement from the neighboring sequents.
The auxiliary row is used only under the denial of availability.
At the endpoint the representation still uses Endpoint.sameRecord. -/
namespace LTF.LW
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q a r source available)
open LTF.L1.Rows (rel un)
open LTF.G.UnitPA (first unique_first numeric_spec)
open LTF.G.UnitPA.Coded (positive_below)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M}

def old (ρ : Fin 8 → M) (x : M) := sat (ext x ρ) source.old

theorem imageAt (ρ : Fin 8 → M) (y : M) :
    (∃ x, sat (ext x (ext y ρ)) a.copy) ↔ old ρ y := by
  constructor
  · rintro ⟨x,cp⟩
    obtain ⟨hx,e⟩ := (source.copy_spec ρ x y).mp cp
    rw [← e]
    exact hx
  · exact fun h => ⟨y,(source.copy_spec ρ y y).mpr ⟨h,rfl⟩⟩

theorem needsRow (h : sat ρ (L1.Rows.cover a)) {y : M} (hy : old ρ y) :
    ∃ z, Elt ρ y z := by
  simp only [L1.Rows.cover,sat,sat_ex,sat_and,unary 1,unary 2,binary 2,peel 1,peel 0] at h
  have im : sat (ext y ρ) (L1.Rows.old a) := by
    simp only [L1.Rows.old,sat_ex,binary 2,peel 1,peel 0]
    exact (imageAt ρ y).mpr hy
  obtain ⟨z,_,e,_⟩ := h y im
  exact ⟨z,e⟩

/-- An old label whose cell has seventh entry zero. The label itself
has nonzero cell code and so is outside the numeric branch. -/
private theorem positiveOld {p : M} (path : sat (ext p ρ) (first source.path))
    (pos : lt (num 0) p) : ∃ y, old ρ y ∧ ∀ z, ¬NumAt ρ y z := by
  let c : Fin 7 → M := fun _ => num 0
  let y := pair (pack c) (num 0)
  refine ⟨y,(source.old_spec ρ y).mpr ⟨p,path,?_⟩,?_⟩
  · exact (positive_below (ext y (ext p ρ)) (.var 0) (.var 1) c (num 0) rfl).mpr pos
  · intro z h
    obtain ⟨u,_,e,_,_⟩ := (numeric_spec ρ y z).mp h
    have eq : pack c = num 0 := (pair_inj e).1
    have gt : lt (num 0) (pack c) :=
      pair_pos (c 0) (pack (fun i : Fin 6 => c i.succ))
    rw [eq] at gt
    exact lt_irrefl _ gt

/-- If there is no path then the original copy has empty image.
Otherwise R03 supplies an incident edge. Under the denial of the
window this must be a G visit, giving a row at the actual first marker. -/
theorem rawImage (no : ¬sat ρ available) (cover : sat ρ (L1.Rows.cover a))
    (positive : ∀ p, sat (ext p ρ) source.path → lt (num 0) p) :
    ∃ w, ∀ y, Elt ρ y w ↔ old ρ y := by
  by_cases existsOld : ∃ x, old ρ x
  · obtain ⟨x,hx⟩ := existsOld
    obtain ⟨p,path,_⟩ := (source.old_spec ρ x).mp hx
    have pos := positive p (((G.UnitPA.first_spec source.path ρ p).mp path).1)
    obtain ⟨y,hy,off⟩ := positiveOld path pos
    obtain ⟨z,e⟩ := needsRow cover hy
    have away : ¬ RecAt ρ z := fun hz => no (ofRecord e hz)
    obtain ⟨w,row⟩ := rowFor (readOutside away (off z) e).2 p
    refine ⟨w,fun v => (row v).trans ?_⟩
    constructor
    · exact fun h => (source.old_spec ρ v).mpr ⟨p,path,h⟩
    · intro h
      obtain ⟨b,hb,below⟩ := (source.old_spec ρ v).mp h
      rw [unique_first source.path ρ p b path hb]
      exact below
  · exact ⟨zeroLabel M,fun x => iff_of_false (emptyZero no x)
      (fun hx => existsOld ⟨x,hx⟩)⟩

theorem represented (no : ¬sat ρ available)
    (row : ∃ w, ∀ y, Elt ρ y w ↔ old ρ y) : sat ρ a.represented := by
  obtain ⟨w,hw⟩ := row
  change sat ρ (.ex (.and (un 1 a.upper 0) (.and a.raw
    (.all (.all (a.conditions (.iff (a.member 2) a.image)))))))
  rw [sat_ex]
  refine ⟨w,(sat_and ..).mpr ⟨(unary 1 _ _ _).mpr (allHigh no w),(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · change sat (ext w ρ) (.all (.iff (rel 2 a.edge 0 1)
      (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0))))
    simp only [sat,sat_iff,sat_and,sat_ex,binary 2,binary 3,unary 2,peel 2,peel 1,peel 0]
    intro v
    exact (hw v).trans ⟨fun h => ⟨(imageAt ρ v).mpr h,allHigh no v⟩,
      fun h => (imageAt ρ v).mp h.1⟩
  · intro u v _ eq
    exact (noSim no w u ((binary 3 (ext v (ext u (ext w ρ))) a.sim 2 1).mp eq)).elim

/-- Only T01 and T09 on one and the same witness formula. -/
def OrderData : Prop :=
  ∃ p : Form 14, Proof (a.represented :: r.qualified q) (hide 8 6 p) ∧
    Proof (p :: L1.Top.raised (a.represented :: r.qualified q) 6) (L1.Top.ordered a)

theorem orderData (build : L1.Top.Construction a (a.represented :: r.qualified q)) :
    OrderData := by
  obtain ⟨p,choose,fields⟩ := build
  exact ⟨p,choose,fields.order⟩

theorem orderNeedsWindow (data : OrderData)
    (ctx : SatCtx ρ (a.represented :: r.qualified q)) : sat ρ available := by
  obtain ⟨p,choose,order⟩ := data
  have h := soundCtx (L1.Top.mapHidden 6 choose order) ρ ctx
  simp only [hide,sat_ex,L1.Top.ordered,L1.Top.member,sat_and] at h
  obtain ⟨K,l,b,V,W,e,z,_,_,sim⟩ := h
  exact Classical.byContradiction (fun no =>
    noSim no z l ((binary 7 _ a.sim 0 5).mp sim))

end LTF.LW
