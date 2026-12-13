import LTF.UG4.Shift

/-! Closure under a bounded universal quantifier. The forward
direction uses existence of every updated assignment. In the other
direction any legal assignment has a value at the bound slot. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)

set_option maxRecDepth 8192

def coordinates (p : Formula) := imp g (iff (query 51 32 10) p)

def rename (p : Formula) (x y z : Nat) (q : Formula) : Bool :=
  let a := coordinates p
  let b := a.change 10 40
  let d := b.change 60 x
  let e := d.change 61 y
  (all 60 (all 61 (all 62 a))).allowed 10 40 &&
  ((all 61 (all 62 b)).allowed 60 x &&
  ((all 62 d).allowed 61 y && (e.allowed 62 z &&
  decide (e.change 62 z = imp (atValues 40 x y z) (iff (query 51 32 40) q)))))

variable {Γ : List Formula} {i j k x y z : Nat} {p q : Formula}

private def specializeNew
    (a : Seq Γ (token 32 p)) (b : Seq Γ (atValues 40 x y z))
    (v : rename p x y z q = true) : Seq Γ (iff (query 51 32 40) q) := by
  simp only [rename,Bool.and_eq_true,decide_eq_true_eq] at v
  have h : Seq Γ (all 10 (all 60 (all 61 (all 62 (coordinates p))))) := a.second.spec.spec
  have u := h.inst 40 v.1
  let r := (coordinates p).change 10 40
  have d : Seq Γ (all 60 (all 61 (all 62 r))) := u
  have e : Seq Γ (all 61 (all 62 (r.change 60 x))) := d.inst x v.2.1
  have m : Seq Γ (all 62 ((r.change 60 x).change 61 y)) := by
    have w := e.inst y v.2.2.1
    exact w
  have t : Seq Γ (imp (atValues 40 x y z) (iff (query 51 32 40) q)) := by
    rw [← v.2.2.2.2]
    exact m.inst z v.2.2.2.1
  exact t.mp b

def scope (k : Nat) (p : Formula) := [g,tested k,token 32 p,basis]

private def compareAt (m : Tree (patch k x y z))
    (u : rename p x y z q = true) :
    Seq (updated k::scope k p) (iff (query 51 32 40) q) := by
  let Γ := updated k::scope k p
  have a : Seq Γ basis := Seq.top.weak.weak.weak.weak
  have t : Seq Γ (token 32 p) := Seq.top.weak.weak.weak
  have b := (((Seq.mp.liftTree m).mp a).mp (Seq.top : Seq (scope k p) g).weak).mp Seq.top
  exact specializeNew t b u

private def frameHere (d : Tree (shiftRule k)) (p : Formula) : Seq (scope k p) (frame k) := by
  have a : Seq (scope k p) basis := Seq.top.weak.weak.weak
  exact ((Seq.mp.liftTree d).mp a).mp Seq.top

def guardFree (k j : Nat) (p q : Formula) :=
  clean 40 (mem 63 j :: literal k :: scope k p) &&
  (!(q.occurs 40) && clean 63 (literal k::scope k p))

private def advance (d : Tree (shiftRule k)) (b : Tree (beneath j))
    (f : guardFree k j p q = true)
    (t : Seq (updated k::scope k p) (iff (query 51 32 40) (imp (mem 63 j) q))) :
    Seq (scope k p) (imp (literal k) (all 63 (imp (mem 63 j) q))) := by
  simp only [guardFree,Bool.and_eq_true,Bool.not_eq_true'] at f
  have e := (Seq.mp.liftTree b).mp (Seq.top : Seq (scope k p) g)
  have a := (frameHere d p).first.spec
  apply Seq.intro
  apply Seq.gen 63 _ (clearSlots f.2.2)
  apply Seq.intro
  let Δ := mem 63 j::literal k::scope k p
  have m : Seq Δ (mem 63 j) := Seq.top
  have l : Seq Δ (literal k) := Seq.top.weak
  have u := a.weak.weak.mp (e.weak.weak.mp m)
  apply Seq.obtainEx u _ (clearSlots f.1) f.2.1
  have w : Seq (updated k::Δ) (updated k) := Seq.top
  have v := t.intro.weak.weak.weak.mp w
  exact (v.first.mp (l.spec.weak.mp w.first)).mp m.weak

def reverseFree (k i : Nat) (p : Formula) :=
  clean 40 (all i p::scope k p) && clean 63 (revised k::all i p::scope k p)

private def retreat (d : Tree (shiftRule k)) (f : reverseFree k i p = true)
    (a : p.allowed i 63 = true)
    (t : Seq (updated k::scope k p) (iff (query 51 32 40) (p.change i 63))) :
    Seq (scope k p) (imp (all i p) (literal k)) := by
  simp only [reverseFree,Bool.and_eq_true] at f
  have e := (frameHere d p).second.spec
  apply Seq.intro
  apply Seq.gen 40 _ (clearSlots f.1)
  apply Seq.intro
  let Δ := revised k::all i p::scope k p
  have m : Seq Δ (revised k) := Seq.top
  have l : Seq Δ (all i p) := Seq.top.weak
  apply Seq.obtainEx (e.weak.weak.mp m) _ (clearSlots f.2) (by decide)
  have w : Seq (query 40 k 63::Δ) (updated k) := Seq.pair m.weak Seq.top
  have v := t.intro.weak.weak.weak.mp w
  exact v.second.mp (l.inst 63 a).weak

def repAll (s : Tree (slotRule k)) (d : Tree (shiftRule k)) (m : Tree (patch k x y z))
    (b : Tree (beneath j)) (h : Rep (imp (mem i j) p))
    (u : rename (imp (mem i j) p) x y z ((imp (mem i j) p).change i 63) = true :=
      by decide +kernel)
    (v : (imp (mem i j) p).change i 63 = imp (mem 63 j) (p.change i 63) := by rfl)
    (f : guardFree k j (imp (mem i j) p) (p.change i 63) = true := by decide +kernel)
    (e : reverseFree k i (imp (mem i j) p) = true := by decide +kernel)
    (a : (imp (mem i j) p).allowed i 63 = true := by decide +kernel)
    (w : Alpha.check 50 (all 63 (imp (mem 63 j) (p.change i 63))) (all i (imp (mem i j) p)) =
      true := by decide +kernel)
    (o : opens 32 (imp (mem i j) p) = true := by decide +kernel)
    (n : available [tested k,token 32 (imp (mem i j) p),basis] = true := by decide +kernel)
    (l : fits 33 (all i (imp (mem i j) p)) = true := by decide +kernel)
    (r : clean 33 [token 32 (imp (mem i j) p),basis] = true := by decide +kernel)
    (t : (ex 22 (token 22 (all i (imp (mem i j) p)))).occurs 33 = false := by decide +kernel)
    (y0 : (ex 22 (token 22 (all i (imp (mem i j) p)))).occurs 32 = false := by decide +kernel) :
    Rep (all i (imp (mem i j) p)) := by
  let φ := imp (mem i j) p
  let Γ := [tested k,token 32 φ,basis]
  have x₀ := compareAt m u
  have q := retreat d e a x₀
  rw [v] at x₀
  have m₀ := advance d b f x₀
  have m₁ : Seq (g::Γ) (imp (literal k) (all i φ)) :=
    Seq.intro ((Seq.mp.liftTree (Alpha.sound _ _ _ w)).mp (m₀.weak.mp Seq.top))
  have a₀ : Seq Γ (tested k) := Seq.top
  have h₀ := sealEvaluation n (link (specialize a₀.weak Seq.top) (Seq.pair m₁ q))
  have z₀ := close l (Seq.pair a₀.first h₀)
  have h₁ : Seq [token 32 φ,basis] basis := Seq.top.weak
  have t₀ := ((Seq.mp.liftTree s).mp h₁).mp Seq.top.first
  have d₀ := Seq.obtainEx t₀ z₀ (clearSlots r) t
  exact (Seq.obtainEx (openToken o h) d₀ (clearSlots (by decide)) y0).intro.proof

end LTF.UG4.Transfer.Syntax
