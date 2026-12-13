import LTF.E.Atomic
import LTF.E.Record
import LTF.E.Cells

/-! A concrete bounded relation on a single old edge. The key used for
equality can be a label, a cell or a quotient value. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H len P m : Nat} {B : Col} {T : Nat → Col} {X Y : Type}
    {L : Slots s (B H+1) X} {pre : Nat → X → X → Prop} {low : X → Col → Prop}
    {R : X → X → Prop} {cell : X → Cell} {d : Cell} {a : Fin 6 → Nat}

abbrev GraphData := Unit × Cell × Cell

def graphSlots (s h : Nat) : Slots s h GraphData :=
  Cell.bundle (Slots.singleton s h)

def graphOrigin (T : Nat → Col) (P : Nat) (d : Cell) (m : Nat) (a : Fin 6 → Nat) :=
  origin T P ((),d,Cell.pos m a) (a 0)

theorem Cell.bounds (proj : Cell.Projection L cell) :
    Bounds (graphSlots s (B H+1)) L 5 (fun x => (cell x).top) (Cell.range s cell) :=
  ⟨Cell.rangeBack,Cell.rangeMove proj,Cell.rangeSafe cell,Cell.rangeExtend proj⟩

/-- Initial numerical bounds for an arbitrary pair of old cells. -/
structure Domain (s H : Nat) (B : Col) (P : Nat) (T : Nat → Col)
    (d : Cell) (m : Nat) (a : Fin 6 → Nat) : Prop where
  small : d.Valid (B H+1) (T 0 0)
  large : (Cell.pos m a).Valid (B H+1) (T 0 0)
  below : d.Below (.pos m a)
  after : (d.move s P).Below (.pos m a)
  witness : Eligible s (Cell.column a) (T 0)

/-- The full finite qualification test for this particular reader. -/
def Atom.full (atom : Atom L pre R) (cell : X → Cell) (low : X → Col → Prop)
    (z : Binary GraphData) (U : Col) : Prop :=
  let M := graphSlots s (B H+1)
  Full M L 5 8 low (Cell.range s cell) (atom.guarded M) z.src z.cell U

/-- A membership query uses only the record's source and the given
extended inputs. It never applies the synchronized row to compute an
answer by definition. -/
def Atom.member (atom : Atom L pre R) (cell : X → Cell)
    (z : Binary GraphData) (x y : X) (U : Col) : Prop :=
  let M := graphSlots s (B H+1)
  Binary.member M L 5 8 (Cell.range s cell) (atom.guarded M).pos z x y U

/-- The qualification index is 162. Queries use a bounded later segment.
The witness record is shared by every index k and by every pair x,y. -/
theorem atom_record (sy : Sync s H len B P T) (hH : 6 ≤ H)
    (fit : lastIndex (qualifiedIndex 2 8) 8 ≤ len)
    (dom : Domain s H B P T d m a) (proj : Cell.Projection L cell)
    (lt : Test L 1 low) (o : SlotOrder L (fun x => (cell x).top) pre)
    (refl : ∀ {t z}, L.ok t z → pre t z z) (atom : Atom L pre R) :
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧ z.src = graphOrigin T P d m a ∧
      (∀ k, qualifiedIndex 2 8 ≤ k → k ≤ len → atom.full cell low z (T k)) ∧
      ∀ k, qualifiedIndex 2 8 ≤ k → lastIndex k 8 ≤ len →
      ∀ x y, L.ok (T k 0) x → L.ok (T k 0) y → low x (T k) → low y (T k) →
      let t := T (answerIndex k 8)
      (atom.member cell z (L.push 0 (t 0) x) (L.push 0 (t 0) y) t ↔
        (cell x).AtMost d ∧ (cell y).Below (.pos m a) ∧
          R (L.push P (T (k+1) 0) x) (L.push 0 (T (k+1) 0) y)) := by
  let M := graphSlots s (B H+1)
  have h₀ := (sy.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)
  have hp : M.ok (T 0 0) ((),d,Cell.pos m a) :=
    ⟨trivial,⟨h₀,dom.small⟩,⟨h₀,dom.large⟩⟩
  have fa := dom.large.front (Nat.le_of_lt h₀)
  have fl : qualifiedIndex 2 8 ≤ len := Nat.le_trans (by decide :
    qualifiedIndex 2 8 ≤ lastIndex (qualifiedIndex 2 8) 8) fit
  have hc : a 0 < T 0 0 := Nat.lt_of_le_of_lt (fa.mono (Nat.zero_le _) (Nat.le_refl _))
    dom.large.2.2.2
  have src := syncOrigin sy hp hc (show 5 ≤ H by omega)
    (Nat.le_trans (by decide : 1 ≤ qualifiedIndex 2 8) fl)
  obtain ⟨z,zc,zs,q,ans⟩ := fixed_record (A := atom.signs M) sy hp (topTest _ 1)
    (atom.rules M hH lt o refl) trivial (Cell.bounds proj) hH fa dom.large.2.2.2 dom.witness fl
  refine ⟨z,zc,zs,q,?_⟩
  intro k hk kl x y hx hy lx ly t
  have h := ans k hk kl x y hx hy lx ly (fun _ => trivial)
    (fun _ => Classical.em _)
  have eq : Cell.range s cell z.src x y ↔
      (cell x).AtMost d ∧ (cell y).Below (.pos m a) := by
    rw [zs]
    exact Cell.range_iff src rfl rfl dom.below dom.after
  rw [eq, and_assoc] at h
  rw [zs] at h
  exact h

/-- Equality on visible values. The two input bounds appear on the
same side of the biconditional in every instance, including when x is
at the bottom cell. -/
theorem restrictionGraph (sy : Sync s H len B P T) (hH : 6 ≤ H) (fit : 320 ≤ len)
    (dom : Domain s H B P T d m a) (proj : Cell.Projection L cell)
    (lt : Test L 1 low) (o : SlotOrder L (fun x => (cell x).top) pre)
    (refl : ∀ {t z}, L.ok t z → pre t z z) (key : X → Y)
    (move : ∀ {t j x y}, L.ok t x → L.ok t y → Row s (B H+1) j → act s j t < s →
      (key (L.push j (act s j t) x) = key (L.push j (act s j t) y) ↔ key x = key y))
    (same : ∀ {t x y}, L.ok t x → L.ok t y → pre t x y → key x = key y) :
    let atom := Atom.ofKey key move same
    ∃ z : Binary GraphData, z.cell = Cell.column a ∧ z.src = graphOrigin T P d m a ∧
      (∀ k, 162 ≤ k → k ≤ len → atom.full cell low z (T k)) ∧
      ∀ k, 162 ≤ k → k + 158 ≤ len →
      ∀ x y, L.ok (T k 0) x → L.ok (T k 0) y → low x (T k) → low y (T k) →
      let t := T (k+147)
      (atom.member cell z (L.push 0 (t 0) x) (L.push 0 (t 0) y) t ↔
        (cell x).AtMost d ∧ (cell y).Below (.pos m a) ∧
          key (L.push P (T (k+1) 0) x) = key (L.push 0 (T (k+1) 0) y)) :=
  atom_record sy hH fit dom proj lt o refl (Atom.ofKey key move same)

end LTF.E
