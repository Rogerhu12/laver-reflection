import LTF.E.Frame
import LTF.E.Forward

/-! Duality after two rejections and input order for guarded readings. -/

namespace LTF.E
open Laver Laver.Columns

variable {s H r g n : Nat} {B : Col} {X D : Type} {P : Slots s (B H+1) X}
    {Γ K : Signs.Test (Point.frame H B P)} {A : X → Col → Prop}

/-- One abstraction lifts a conflict across double rejection. -/
theorem Test.doubleCross (a : Test P r A) (hr : r+1 < H)
    (cl : Signs.Closes n (Γ.both ((a.interp (by omega)).both K))) :
    Signs.Closes (n+1) (Γ.both ((a.rejection_test.rejection_test.interp hr).both K)) := by
  intro w v step h
  have cross := (a.reject (by omega)).abstracted (P := Γ.both K) (n := n)
    (fun e p => cl e ⟨p.1.1,p.2,p.1.2⟩) step ⟨h.1,h.2.2⟩
  exact (a.rejection_test.reject hr).clash cross
    ((a.rejection_test.rejection_test.interp hr).stable step h.2.1)

/-- Two extra edges suffice even when *both* signs occur under double
rejection. This uses only incompatibility of the two original signs. -/
theorem Two.doubleClash (a : Two P r) (hr : r+1 < H)
    (dual : Signs.Dual Γ (a.pair (by omega)) g) :
    Signs.Closes (g+2) (Γ.both ((a.hp.rejection_test.rejection_test.interp hr).both
      (a.hn.rejection_test.rejection_test.interp hr))) := by
  apply a.hp.doubleCross hr
  intro w v step h
  exact a.hn.doubleCross (Γ := Γ) (K := (a.hp.interp (by omega)))
    (n := g) hr (fun e p => dual.direct e ⟨p.1,p.2.2,p.2.1⟩)
    step ⟨h.1,h.2.2,h.2.1⟩

variable {M : Slots s (B H+1) D} {L : Slots s (B H+1) X}
    {pre : Nat → X → X → Prop} {cut : X → Nat} {G J : D × X × X → Col → Prop}

theorem InputMono.weaken (m : InputMono M L r pre G) (h : r ≤ n) :
    InputMono M L n pre G :=
  fun f => m (f.cut h)

theorem InputMono.both (a : InputMono M L r pre G) (b : InputMono M L r pre J) :
    InputMono M L r pre (fun x T => G x T ∧ J x T) :=
  fun f p x y u v i j t => ⟨a f p x y u v i j t.1, b f p x y u v i j t.2⟩

/-- Rejection reverses both input comparisons simultaneously. -/
theorem InputMono.reject (a : InputMono M L r pre G)
    (move : ∀ {t x x' j v}, L.ok t x → L.ok t x' → pre t x x' → Row s (B H+1) j →
      act s j t ≤ v → v < s → pre v (L.push j v x) (L.push j v x')) :
    InputMono M L (r+1) (fun t x y => pre t y x)
      (rejection (M.prod (L.prod L)) r G) := by
  intro T p x y x' y' f hp hx hy hx' hy' i j k z hz hs u hu h
  have q := f.map hs
  have hq := q.lt (Nat.zero_le _)
  have push {x} (h : L.ok (T 0) x) := L.valid h hz (Nat.le_refl _) hq
  exact k z hz hs u hu (a (q.cut (Nat.le_succ _)) (M.valid hp hz (Nat.le_refl _) hq)
    (push hx') (push hy') (push hx) (push hy)
    (move hx' hx i hz (Nat.le_refl _) hq) (move hy' hy j hz (Nat.le_refl _) hq) h)

theorem InputMono.twice (a : InputMono M L r pre G)
    (move : ∀ {t x x' j v}, L.ok t x → L.ok t x' → pre t x x' → Row s (B H+1) j →
      act s j t ≤ v → v < s → pre v (L.push j v x) (L.push j v x')) :
    InputMono M L (r+2) pre (rejection (M.prod (L.prod L)) (r+1)
      (rejection (M.prod (L.prod L)) r G)) :=
  InputMono.reject (a.reject move) (fun x y => move y x)

theorem Two.conjMono (a b : Two (M.prod (L.prod L)) r)
    (o : SlotOrder L cut pre) (ap : InputMono M L r pre a.pos)
    (an : InputMono M L r pre a.neg) (bp : InputMono M L r pre b.pos)
    (bn : InputMono M L r pre b.neg) :
    InputMono M L (r+2) pre (a.conj b).pos ∧ InputMono M L (r+2) pre (a.conj b).neg :=
  by
    let P := M.prod (L.prod L)
    have k : InputMono M L (r+1) (fun t x y => pre t y x)
        (fun x T => rejection P r a.neg x T ∧ rejection P r b.neg x T) :=
      fun f p x y u v i j t => ⟨an.reject o.mono f p x y u v i j t.1,
        bn.reject o.mono f p x y u v i j t.2⟩
    exact ⟨InputMono.twice (ap.both bp) o.mono, k.reject (fun x y => o.mono y x)⟩

/-- For a cell guard, the two directions on E follow from equality of
the cells of comparable labels. No equivalence of formula signs on
comparable labels is required. -/
theorem Two.guardMono (a : Two (M.prod (L.prod L)) r)
    (e : Test (M.prod (L.prod L)) r G) (o : SlotOrder L cut pre)
    (mp : InputMono M L r pre a.pos) (mn : InputMono M L r pre a.neg)
    (ep : InputMono M L r pre G) (en : InputMono M L r (fun t x y => pre t y x) G) :
    InputMono M L (r+3) pre (a.guard e).pos ∧ InputMono M L (r+3) pre (a.guard e).neg := by
  refine ⟨InputMono.weaken (InputMono.twice (ep.both mp) o.mono) (Nat.le_succ _),?_⟩
  let P := M.prod (L.prod L)
  have k : InputMono M L (r+2) (fun t x y => pre t y x)
      (fun x T => rejection P (r+1) (rejection P r G) x T ∧ rejection P r a.neg x T) :=
    fun f p x y u v i j t => ⟨en.twice (fun x y => o.mono y x) f p x y u v i j t.1,
      mn.reject o.mono (f.cut (Nat.le_succ _)) p x y u v i j t.2⟩
  intro T p x y u v f
  exact k.reject (fun x y => o.mono y x) f

end LTF.E
