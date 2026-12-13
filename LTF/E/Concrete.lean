import LTF.E.Graph

/-! Specialization to the six coordinates, with all slot and equality
laws proved. Three initial edges supply the larger cell and its witness. -/
namespace LTF.E
open Laver Laver.Columns

variable {s h t v H len P m : Nat} {B : Col} {T : Nat → Col}
    {d x : Cell} {a : Fin 6 → Nat}

theorem Cell.Valid.raise (hx : x.Valid h t) (tv : t ≤ v) : x.Valid h v := by
  cases x with
  | bot => trivial
  | pos p a => exact ⟨hx.1,hx.2.1,hx.2.2.1,Nat.lt_of_lt_of_le hx.2.2.2 tv⟩

theorem Cell.Valid.below (hx : x.Valid h m) (a : Fin 6 → Nat) : x.Below (.pos m a) := by
  cases x with
  | bot => trivial
  | pos p b => exact hx.2.2.2

theorem cellAtom (s h : Nat) : Atom (Cell.slots s h) (fun _ x y => x = y) Eq where
  move := by
    intro t j x y hx hy _ sm
    exact ⟨hx.2.injective hy.2 (Nat.le_refl _) sm,congrArg (Cell.move s j)⟩
  compare := by
    intro t x y u v _ _ _ _ ex ey
    rw [ex,ey]

def cellFull (s H : Nat) (B : Col) (z : Binary GraphData) (U : Col) : Prop :=
  Full (graphSlots s (B H+1)) (Cell.slots s (B H+1)) 5 8 (fun _ _ => True) (Cell.range s id)
    ((cellAtom s (B H+1)).guarded (graphSlots s (B H+1))) z.src z.cell U

def cellMember (s H : Nat) (B : Col) (z : Binary GraphData) (x y : Cell) (U : Col) : Prop :=
  Binary.member (graphSlots s (B H+1)) (Cell.slots s (B H+1)) 5 8 (Cell.range s id)
    ((cellAtom s (B H+1)).guarded (graphSlots s (B H+1))).pos z x y U

theorem cellGraph (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 320 ≤ len)
    (dom : Domain s H B P T d m a) :
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧ z.src = graphOrigin T P d m a ∧
      (∀ k, 162 ≤ k → k ≤ len → cellFull s H B z (T k)) ∧
      ∀ k, 162 ≤ k → k + 158 ≤ len →
      ∀ x y : Cell, x.Valid (B H+1) (T k 0) → y.Valid (B H+1) (T k 0) →
        (cellMember s H B z x y (T (k+147)) ↔
          x.AtMost d ∧ y.Below (.pos m a) ∧ x.move s P = y) := by
  obtain ⟨z,zc,zs,q,ans⟩ := atom_record sy hH fit dom Cell.slotsProjection
    (topTest _ 1) (Cell.slotOrder (Nat.succ_pos _)) (fun _ => rfl) (cellAtom _ _)
  refine ⟨z,zc,zs,q,?_⟩
  intro k hk kl x y hx hy
  let L := Cell.slots s (B H+1)
  have hs := (sy.usable k (by omega)).dst.lt (Nat.zero_le _)
  have xx : L.ok (T k 0) x := ⟨hs,hx⟩
  have yy : L.ok (T k 0) y := ⟨hs,hy⟩
  have result := ans k hk kl x y xx yy trivial trivial
  change cellMember s H B z (x.move s 0) (y.move s 0) (T (k+147)) ↔
    x.AtMost d ∧ y.Below (.pos m a) ∧ x.move s P = y.move s 0 at result
  rwa [show x.move s 0 = x from L.unit xx,show y.move s 0 = y from L.unit yy] at result

def afterThree (T : Nat → Col) (i : Nat) := T (3+i)

def anchor (T : Nat → Col) (i : Fin 6) := T 2 i.val

theorem tailSync (sy : Sync s H len B P T) (hl : 3 ≤ len) :
    Sync s H (len-3) B P (afterThree T) :=
  ⟨sy.row,sy.member,fun i hi => sy.usable (3+i) (by omega),
    fun i hi => sy.edges (3+i) (by omega),fun i hi => sy.move (3+i) (by omega)⟩

theorem trialDomain (sy : Sync s H len B P T) (hH : 6 ≤ H) (hl : 3 ≤ len)
    (hd : d.Valid (B H+1) (T 0 0)) :
    Domain s H B P (afterThree T) d (T 1 0) (anchor T) := by
  have e₀ := sy.edges 0 (by omega)
  have e₁ := sy.edges 1 (by omega)
  have e₂ := sy.edges 2 (by omega)
  have he := e₀.before (Nat.zero_le _) (Nat.zero_le _)
  have h₁ := e₀.dst.lt (Nat.zero_le _)
  have ht := (e₀.trans (e₁.trans e₂)).before (Nat.zero_le _) (Nat.zero_le _)
  have pd : (d.move s P).Valid (B H+1) (T 1 0) :=
    hd.move (Nat.le_of_lt (Nat.lt_trans he h₁)) (Nat.le_of_eq (congrFun (sy.move 0 (by omega)) 0)) h₁
  refine ⟨hd.raise (Nat.le_of_lt ht),⟨(sy.usable 1 (by omega)).sep,
    e₁.before (Nat.zero_le _) (Nat.zero_le _),?_,e₂.before (show 5 ≤ H by omega) (Nat.zero_le _)⟩,
    (hd.raise (Nat.le_of_lt he)).below _,pd.below _,?_⟩
  · intro i j hi
    exact e₂.src.strict i.val j.val hi (by omega)
  · obtain ⟨q,w⟩ := e₂.atPos 5 hH
    refine ⟨q,w.small,w.fix,?_,w.guard⟩
    intro i hi
    simp only [Cell.column,dite_eq_left (show i < 6 by omega)]
    exact w.agree i hi

/-- All premises refer just to the supplied trial and its initial input
cell. The anchor and the old source are specified explicitly. -/
theorem trialGraph (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 323 ≤ len)
    (hd : d.Valid (B H+1) (T 0 0)) :
    ∃ z : Binary GraphData, z.cell = Cell.column (anchor T) ∧
      z.src = graphOrigin (afterThree T) P d (T 1 0) (anchor T) ∧
      (∀ k, 165 ≤ k → k ≤ len → cellFull s H B z (T k)) ∧
      ∀ k, 165 ≤ k → k + 158 ≤ len →
      ∀ x y : Cell, x.Valid (B H+1) (T k 0) → y.Valid (B H+1) (T k 0) →
        (cellMember s H B z x y (T (k+147)) ↔
          x.AtMost d ∧ y.Below (.pos (T 1 0) (anchor T)) ∧ x.move s P = y) := by
  obtain ⟨z,zc,zs,q,ans⟩ := cellGraph (tailSync sy (by omega)) hH (by omega)
    (trialDomain sy hH (by omega) hd)
  refine ⟨z,zc,zs,?_,?_⟩
  · intro k hk kl
    simpa only [afterThree,show 3+(k-3)=k by omega] using q (k-3) (by omega) (by omega)
  · intro k hk kl
    simpa only [afterThree,show 3+(k-3)=k by omega,show 3+(k-3+147)=k+147 by omega]
      using ans (k-3) (by omega) (by omega)

end LTF.E
