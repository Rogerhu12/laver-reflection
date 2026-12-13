import LTF.E.Bridge
import LTF.E.Guard

/-! Decided atomic relations. Row invariance is a property of the atom on
two ordinary labels. It does not mention a synchronization or a record. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H h : Nat} {B : Col} {X D : Type} {L : Slots s (B H+1) X}
    {M : Slots s (B H+1) D} {pre : Nat → X → X → Prop}
    {cut : X → Nat} {R : X → X → Prop} {low : X → Col → Prop}

theorem topTest (P : Slots s h X) (r : Nat) : Test P r (fun _ _ => True) :=
  ⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩

structure Atom (L : Slots s h X) (pre : Nat → X → X → Prop)
    (R : X → X → Prop) : Prop where
  move : ∀ {t j x y}, L.ok t x → L.ok t y → Row s h j → act s j t < s →
    (R (L.push j (act s j t) x) (L.push j (act s j t) y) ↔ R x y)
  compare : ∀ {t x y a b}, L.ok t x → L.ok t y → L.ok t a → L.ok t b →
    pre t x a → pre t y b → (R x y ↔ R a b)

namespace Atom

def signs (M : Slots s (B H+1) D) (a : Atom L pre R) : Two (M.prod (L.prod L)) 1 where
  pos z _ := R z.2.1 z.2.2
  neg z _ := ¬ R z.2.1 z.2.2
  hp := by
    constructor
    · intro T x j f h hj ht p
      exact (a.move h.2.1 h.2.2 hj ((f.map ht).lt (Nat.zero_le _))).mpr p
    · intro S T x _ _ h he _ p
      rw [← he 0 (by decide),(M.prod (L.prod L)).unit h]
      exact p
  hn := by
    constructor
    · intro T x j f h hj ht p u
      exact p ((a.move h.2.1 h.2.2 hj ((f.map ht).lt (Nat.zero_le _))).mp u)
    · intro S T x _ _ h he _ p
      rw [← he 0 (by decide),(M.prod (L.prod L)).unit h]
      exact p

/-- Atomic signs are complementary without any totality of the reader. -/
theorem dual (a : Atom L pre R) (hh : 1 < H)
    (Γ : Signs.Test (Point.frame H B (M.prod (L.prod L)))) :
    Signs.Dual Γ ((a.signs M).pair hh) 1 := by
  constructor
  · exact fun _ p => p.2.2 p.2.1
  · intro w _ _ p
    by_cases z : R w.arg.2.1 w.arg.2.2
    · exact ((a.signs M).hp.reject hh).clash (w := w) z p.2.1
    · exact ((a.signs M).hn.reject hh).clash (w := w) z p.2.2

/-- The gate is trivial for a globally decided atom. In this case the
reader works even at low-qualified inputs. -/
def guarded (M : Slots s (B H+1) D) (a : Atom L pre R) :
    Two (M.prod (L.prod L)) 4 :=
  (a.signs M).guard (topTest _ 1)

def rules (M : Slots s (B H+1) D) (a : Atom L pre R)
    (hH : 6 ≤ H) (lt : Test L 1 low) (o : SlotOrder L cut pre)
    (refl : ∀ {t z}, L.ok t z → pre t z z) :
    Guards M L 5 4 0 8 (fun _ _ => True) low cut pre (a.guarded M) := by
  let Γ := (topTest (M.prod (L.prod L)) 0).interp (Nat.zero_le H)
  have mp : InputMono M L 1 pre (a.signs M).pos :=
    fun _ _ hx hy hu hv x y => (a.compare hx hy hu hv x y).mp
  have mn : InputMono M L 1 pre (a.signs M).neg :=
    fun _ _ hx hy hu hv x y f p => f ((a.compare hx hy hu hv x y).mpr p)
  have mono := (a.signs M).guardMono (topTest _ 1) o mp mn
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨by decide,hH,Nat.zero_le _,topTest _ _,lt,o,refl,mono.1,mono.2,Γ,?_,
    fun _ _ _ => trivial⟩
  exact ((a.signs M).guardRule (topTest _ 1) (by omega)).guarded
    (a.dual (by omega) (Γ.both ((topTest _ 1).interp (by omega))))

/-- Equality of visible values is an atom when simultaneous movement
reflects equality and comparison preserves the visible value. -/
theorem ofKey {Y : Type} (key : X → Y)
    (move : ∀ {t j x y}, L.ok t x → L.ok t y → Row s (B H+1) j → act s j t < s →
      (key (L.push j (act s j t) x) = key (L.push j (act s j t) y) ↔ key x = key y))
    (same : ∀ {t x y}, L.ok t x → L.ok t y → pre t x y → key x = key y) :
    Atom L pre (fun x y => key x = key y) := by
  refine ⟨move,?_⟩
  intro t x y a b hx hy ha hb i j
  rw [same hx ha i,same hy hb j]

end Atom
end LTF.E
