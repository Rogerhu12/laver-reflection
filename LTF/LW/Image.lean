import LTF.LW.Bottom
import LTF.L1.Top

/-! R03 under the original copy graph. If the old image is inhabited,
then transitivity forces the covering row to be the E descriptor.
Only the empty-image branch needs the separate order input. -/
namespace LTF.LW
open Laver.Arith LTF.A.Model
open LTF.Endpoint (q a r source available)
open LTF.L1.Rows (rel un)
open LTF.G.UnitPA (first numeric_spec not_numeric positive_unique)
open LTF.G.UnitPA.Coded (positive_below)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M}

def old (ρ : Fin 8 → M) (x : M) := sat (ext x ρ) source.old

omit [IsPA M] in
theorem imageAt (ρ : Fin 8 → M) (y : M) :
    (∃ x, sat (ext x (ext y ρ)) a.copy) ↔ old ρ y := by
  constructor
  · rintro ⟨x,cp⟩
    obtain ⟨hx,e⟩ := (source.copy_spec ρ x y).mp cp
    rw [← e]
    exact hx
  · exact fun h => ⟨y,(source.copy_spec ρ y y).mpr ⟨h,rfl⟩⟩

omit [IsPA M] in
private theorem needsRow (h : sat ρ (L1.Rows.cover a)) {y : M} (hy : old ρ y) :
    ∃ z, Elt ρ y z ∧ ∀ w, Elt ρ w z → ∀ x, Elt ρ x w → Elt ρ x z := by
  simp only [L1.Rows.cover,sat,sat_ex,sat_and,unary 1,unary 2,binary 2,binary 3,
    binary 4,peel 3,peel 2,peel 1,peel 0] at h
  have im : sat (ext y ρ) (L1.Rows.old a) := by
    simp only [L1.Rows.old,sat_ex,binary 2,peel 1,peel 0]
    exact (imageAt ρ y).mpr hy
  obtain ⟨z,_,e,closed⟩ := h y im
  exact ⟨z,e,closed⟩

/-- Every positive marker admits this nonnumeric label. -/
private def point (x : M) : M := pair (pack (fun _ : Fin 7 => x)) (num 0)

private theorem pointBelow (ρ : Fin 8 → M) (x p : M) :
    Below ρ (point x) p ↔ lt x p :=
  positive_below (ext (point x) (ext p ρ)) (.var 0) (.var 1)
    (fun _ : Fin 7 => x) (num 0) rfl

private theorem pointOff (ρ : Fin 8 → M) (x z : M) : ¬ NumAt ρ (point x) z := by
  intro h
  obtain ⟨u,_,e,_,_⟩ := (numeric_spec ρ (point x) z).mp h
  let c : Fin 7 → M := fun _ => x
  have eq : pack c = num 0 := (pair_inj e).1
  have gt : lt (num 0) (pack c) :=
    pair_pos (c 0) (pack (fun i : Fin 6 => c i.succ))
  rw [eq] at gt
  exact lt_irrefl _ gt

/-- A transitive raw cover of the zero-coordinate cell cannot be an
outside row. If its marker is g, it contains the row at g+1 with last
coordinate zero, which in turn contains the point at g. -/
theorem forceRecord (cover : sat ρ (L1.Rows.cover a))
    (positive : ∀ p, sat (ext p ρ) source.path → lt (num 0) p)
    (nonempty : ∃ x, old ρ x) : sat ρ available := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨p,path,_⟩ := (source.old_spec ρ x).mp hx
  have pos := positive p (((G.UnitPA.first_spec source.path ρ p).mp path).1)
  let y := point (num 0 : M)
  have oy : old ρ y := (source.old_spec ρ y).mpr
    ⟨p,path,(pointBelow ρ _ p).mpr pos⟩
  obtain ⟨z,e,closed⟩ := needsRow cover oy
  apply ofRecord e
  apply Classical.byContradiction
  intro away
  obtain ⟨⟨g,tag,b⟩,seen⟩ := readOutside away (pointOff ρ _ z) e
  obtain ⟨w,below,row⟩ := rowFor seen (S g)
  obtain ⟨c,l,u,v,P,addr,got,move⟩ := visitData _ seen
  have tagged := addressTag (ρ := ρ) (z := z) (c := c) (u := u) (v := v) (p := P) addr
  have ew : Elt ρ w z := writeOutside away tagged tag (move c got _ rfl rfl addr)
    (below g ((pointBelow ρ _ g).mp b))
  have hit := closed w ew (point g) ((row _).mpr ((pointBelow ρ g _).mpr (lt_succ_self g)))
  obtain ⟨⟨t,pt,h⟩,_⟩ := readOutside away (not_numeric ρ g _ z tag) hit
  have bad := (pointBelow ρ g t).mp h
  rw [positive_unique ρ g t z tag pt] at bad
  exact lt_irrefl _ bad

omit [IsPA M] in
theorem representedOf (hi : ∀ x, sat (ext x ρ) a.upper)
    (off : ∀ x y, ¬sat (ext x (ext y ρ)) a.sim)
    (row : ∃ w, ∀ y, Elt ρ y w ↔ old ρ y) : sat ρ a.represented := by
  obtain ⟨w,hw⟩ := row
  change sat ρ (.ex (.and (un 1 a.upper 0) (.and a.raw
    (.all (.all (a.conditions (.iff (a.member 2) a.image)))))))
  rw [sat_ex]
  refine ⟨w,(sat_and ..).mpr ⟨(unary 1 _ _ _).mpr (hi w),(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
  · change sat (ext w ρ) (.all (.iff (rel 2 a.edge 0 1)
      (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0))))
    simp only [sat,sat_iff,sat_and,sat_ex,binary 2,binary 3,unary 2,peel 2,peel 1,peel 0]
    intro v
    exact (hw v).trans ⟨fun h => ⟨(imageAt ρ v).mpr h,hi v⟩,
      fun h => (imageAt ρ v).mp h.1⟩
  · intro u v _ eq
    exact (off w u ((binary 3 (ext v (ext u (ext w ρ))) a.sim 2 1).mp eq)).elim

theorem represented (no : ¬sat ρ available)
    (row : ∃ w, ∀ y, Elt ρ y w ↔ old ρ y) : sat ρ a.represented :=
  representedOf (allHigh no) (noSim no) row

/-- Only T01 and T09 on one and the same witness formula. -/
def OrderData : Prop :=
  ∃ p : Form 14, Proof (a.represented :: r.qualified q) (hide 8 6 p) ∧
    Proof (p :: L1.Top.raised (a.represented :: r.qualified q) 6) (L1.Top.ordered a)

theorem orderData (build : L1.Top.Construction a (a.represented :: r.qualified q)) :
    OrderData := by
  obtain ⟨p,choose,fields⟩ := build
  exact ⟨p,choose,fields.order⟩

omit [IsPA M] in
/-- Decode a single member witness before specializing the five
formulas. Slot 4 of the six-label frame becomes slot 5 under z. -/
theorem orderedHasComparison (v : I.Levels) (σ : Fin 14 → M)
    (h : sat σ (L1.Top.ordered v)) :
    ∃ z, sat (ext z (ext (σ 4) (root 6 σ))) v.sim := by
  rw [L1.Top.ordered,L1.Top.member,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  rw [sat_and,sat_and] at hz
  exact ⟨z,(binary 7 (ext z σ) v.sim 0 5).mp hz.2.2⟩

omit [IsPA M] in
theorem hiddenHasComparison (v : I.Levels) (σ : Fin 8 → M)
    (h : sat σ (hide 8 6 (L1.Top.ordered v))) :
    ∃ z x, sat (ext z (ext x σ)) v.sim := by
  simp only [hide,sat_ex] at h
  obtain ⟨k,l,b,u,w,f,t⟩ := h
  obtain ⟨z,hz⟩ := orderedHasComparison v
    (ext f (ext w (ext u (ext b (ext l (ext k σ)))))) t
  exact ⟨z,l,hz⟩

theorem hiddenOrder (data : OrderData) :
    Proof (a.represented :: r.qualified q) (hide 8 6 (L1.Top.ordered a)) := by
  obtain ⟨p,choose,order⟩ := data
  exact L1.Top.mapHidden 6 (p := p) (q := L1.Top.ordered a) choose order

theorem orderNeedsWindow (data : OrderData)
    (ctx : SatCtx ρ (a.represented :: r.qualified q)) : sat ρ available := by
  obtain ⟨x,y,e⟩ := hiddenHasComparison a ρ (soundCtx (hiddenOrder data) ρ ctx)
  exact Classical.byContradiction fun no => noSim no x y e

end LTF.LW
