import LTF.LW.Outside
import LTF.L1.Rows

/-! A necessary condition for quotient comparison. When the restriction
record has no successful response, a nonempty raw row always contains
the bottom numeral. This prevents the outer doubleton of a Kuratowski
pair from being a row. -/
namespace LTF.LW
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (a available)
open LTF.Endpoint.Raw (double reads)
open LTF.G.UnitPA (numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below)

variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M}
  {x y z : M}

def zeroLabel (M : Type) [Ops M] : M := pair (num 0) (num 0)

theorem emptyOff (away : ¬ RecAt ρ (zeroLabel M)) (x : M) : ¬ Elt ρ x (zeroLabel M) := by
  intro e
  by_cases n : NumAt ρ x (zeroLabel M)
  · obtain ⟨u,v,_,code,ltuv⟩ := (numeric_spec ..).mp n
    have eq : (num 0 : M) = v := (pair_inj code).2
    exact not_lt_zero u (eq.symm ▸ ltuv)
  · obtain ⟨⟨p,pos,_⟩,_⟩ := readOutside away n e
    obtain ⟨l,b,eq⟩ := (positive_spec ..).mp pos
    have bad : (num 0 : M) = pair p l := (pair_inj eq).1
    exact lt_irrefl (num 0 : M) (by have g := pair_pos p l; rw [← bad] at g; exact g)

theorem containsOff (away : ¬RecAt ρ z) (e : Elt ρ x z) :
    Elt ρ (zeroLabel M) z := by
  by_cases n : NumAt ρ x z
  · obtain ⟨u,v,_,code,ltuv⟩ := (numeric_spec ..).mp n
    have b : NumAt ρ (zeroLabel M) z :=
      (numeric_spec ..).mpr ⟨num 0,v,rfl,code,lt_of_le_of_lt (zero_le u) ltuv⟩
    exact (exceptRecord away).mpr (fun h => (h b).elim)
  · obtain ⟨⟨p,pos,_⟩,vis⟩ := readOutside away n e
    obtain ⟨c,l,u,v,P,addr,got,move⟩ := visitData _ vis
    have tag := addressTag (ρ := ρ) (z := z) (c := c) (u := u) (v := v) (p := P) addr
    exact writeOutside away tag pos (move c got _ rfl rfl addr)
      (number_below (ext (zeroLabel M) (ext p ρ)) (.var 0) (.var 1) (num 0) rfl)

theorem emptyZero (no : ¬sat ρ available) (x : M) : ¬ Elt ρ x (zeroLabel M) :=
  fun h => emptyOff (fun hz => no (ofRecord h hz)) x h

theorem containsZero (no : ¬sat ρ available) (e : Elt ρ x z) : Elt ρ (zeroLabel M) z :=
  containsOff (fun hz => no (ofRecord e hz)) e

section Unpack
variable {k : Nat}

def root (k : Nat) (σ : Fin (8+k) → M) (j : Fin 8) := σ (param k j)

omit [IsPA M] [Ops M] in
theorem peel (k : Nat) (σ : Fin (8+k) → M) (x : M) :
    root (k+1) (ext x σ) = root k σ := rfl

omit [IsPA M] in
theorem unary (k : Nat) (σ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat σ (L1.Rows.un k p i) ↔ sat (ext (σ i) (root k σ)) p := by
  rw [L1.Rows.un,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v p)
  funext l
  refine Fin.cases ?_ (fun _ => ?_) l <;> rfl

omit [IsPA M] in
theorem binary (k : Nat) (σ : Fin (8+k) → M) (p : Form 10) (i j : Fin (8+k)) :
    sat σ (L1.Rows.rel k p i j) ↔ sat (ext (σ i) (ext (σ j) (root k σ))) p := by
  rw [L1.Rows.rel,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun v => sat v p)
  funext l
  refine Fin.cases ?_ (fun t => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) t <;> rfl

omit [IsPA M] in
private theorem doubleAt (k : Nat) (σ : Fin (8+k) → M) (i j l : Fin (8+k)) :
    sat σ (double a.edge k i j l) ↔
      ∀ w, Elt (root k σ) w (σ l) ↔ (w ≠ σ i → w = σ j) := by
  change sat σ (.all (.iff (L1.Rows.rel (k+1) a.edge 0 l.succ)
    (.imp (.neg (.eq (.var 0) (.var i.succ))) (.eq (.var 0) (.var j.succ))))) ↔ _
  simp only [sat, sat_iff, binary (k+1), peel k, val, ext_zero, ext_succ]
  <;> rfl

end Unpack

omit [IsPA M] in
/-- A witnessed bisimulation must contain the ordered pair it reads.
The two intermediate rows cannot be the empty bottom numeral. -/
theorem noSimOf (empty : ∀ x, ¬ Elt ρ x (zeroLabel M))
    (contains : ∀ u z, Elt ρ u z → Elt ρ (zeroLabel M) z) (x y : M) :
    ¬ sat (ext x (ext y ρ)) a.sim := by
  intro h
  change sat _ (.ex (.and (Endpoint.Raw.bis a.edge) (reads a.edge 3 0 1 2))) at h
  rw [sat_ex] at h
  obtain ⟨b,hb⟩ := h
  have entry := ((sat_and ..).mp hb).2
  simp only [reads,sat_ex,sat_and,doubleAt 6,peel 5,peel 4,peel 3,peel 2,peel 1,peel 0] at entry
  obtain ⟨p,_,u,v,uu,uv,outer⟩ := entry
  have xu : Elt ρ x u := (uu x).mpr (fun _ => rfl)
  have xv : Elt ρ x v := (uv x).mpr (fun ne => (ne rfl).elim)
  have up : Elt ρ u p := (outer u).mpr (fun ne => (ne rfl).elim)
  have vz : zeroLabel M = v := (outer _).mp (contains u p up)
    (fun eq => empty x (eq.symm ▸ xu))
  exact empty x (vz.symm ▸ xv)

theorem noSim (no : ¬sat ρ available) (x y : M) :
    ¬ sat (ext x (ext y ρ)) a.sim :=
  noSimOf (emptyZero no) (fun _ _ => containsZero no) x y

omit [IsPA M] in
theorem allHighOf (empty : ∀ x, ¬ Elt ρ x (zeroLabel M))
    (contains : ∀ u z, Elt ρ u z → Elt ρ (zeroLabel M) z) (x : M) : sat (ext x ρ) a.upper := by
  change sat (ext x ρ) (.neg (.ex (.and (L1.Rows.rel 2 a.edge 1 0)
    (.all (.imp (L1.Rows.rel 3 a.edge 0 1)
      (.ex (.and (L1.Rows.rel 4 a.edge 0 2) (L1.Rows.rel 4 a.edge 0 1))))))))
  simp only [sat,sat_and,sat_ex,binary 2,binary 3,binary 4,peel 3,peel 2,peel 1,peel 0]
  rintro ⟨s,hx,fall⟩
  have z : Elt ρ (zeroLabel M) s := contains x s hx
  obtain ⟨v,_,e⟩ := fall _ z
  exact empty v e

theorem allHigh (no : ¬sat ρ available) (x : M) : sat (ext x ρ) a.upper :=
  allHighOf (emptyZero no) (fun _ _ => containsZero no) x

end LTF.LW
