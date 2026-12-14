import LTF.C.DiagCodes
import LTF.C.TupleUpdate

/-! Three named values and preservation under one-coordinate updates. -/
namespace LTF.C.Hilbert.C2.Triple
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (maps)
set_option maxRecDepth 8192

def names (s x y z : Nat) := conj (query s 20 x)
  (conj (query s 21 y) (query s 23 z))
def pack (s x y z : Nat) := conj (maps s 6 3) (names s x y z)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def reverseNe {Γ : List Formula} {i j : Nat}
    (h : Seq Γ (neg (eq i j))) : Seq Γ (neg (eq j i)) := by
  have e : Seq (eq j i::Γ) (eq j i) := Seq.top
  have n : Seq (eq j i::Γ) (neg (eq i i)) := by
    simpa [Formula.change] using (eqMove e h.weak rfl)
  exact Seq.deny (Seq.ax (.refl i)) n

def change20 : Rule Three.facts (imp (pack 10 50 51 52)
    (imp (LimitCodes.update 20 10 3) (imp (query 40 20 55) (pack 40 55 51 52)))) := by
  let Γ := [query 40 20 55,LimitCodes.update 20 10 3,pack 10 50 51 52,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak.weak.weak
  have s : Seq Γ (pack 10 50 51 52) := Seq.top.weak.weak
  have u : Seq Γ (LimitCodes.update 20 10 3) := Seq.top.weak
  have n := h.second.second.second.second
  have a : Seq Γ (imp (conj (neg (eq 21 20)) (query 10 21 51)) (query 40 21 51)) :=
    (u.second.inst 21 (by decide)).inst 51 (by decide)
  have b : Seq Γ (imp (conj (neg (eq 23 20)) (query 10 23 52)) (query 40 23 52)) :=
    (u.second.inst 23 (by decide)).inst 52 (by decide)
  have y := a.mp (Seq.pair (reverseNe n.first) s.second.second.first)
  have z := b.mp (Seq.pair (reverseNe n.second.first) s.second.second.second)
  have d : Seq Γ (pack 40 55 51 52) :=
    Seq.pair u.first (Seq.pair Seq.top (Seq.pair y z))
  exact d.intro.intro.intro.intro.proof

def change21 : Rule Three.facts (imp (pack 10 50 51 52)
    (imp (LimitCodes.update 21 10 3) (imp (query 40 21 55) (pack 40 50 55 52)))) := by
  let Γ := [query 40 21 55,LimitCodes.update 21 10 3,pack 10 50 51 52,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak.weak.weak
  have s : Seq Γ (pack 10 50 51 52) := Seq.top.weak.weak
  have u : Seq Γ (LimitCodes.update 21 10 3) := Seq.top.weak
  have n := h.second.second.second.second
  have a : Seq Γ (imp (conj (neg (eq 20 21)) (query 10 20 50)) (query 40 20 50)) :=
    (u.second.inst 20 (by decide)).inst 50 (by decide)
  have b : Seq Γ (imp (conj (neg (eq 23 21)) (query 10 23 52)) (query 40 23 52)) :=
    (u.second.inst 23 (by decide)).inst 52 (by decide)
  have x := a.mp (Seq.pair n.first s.second.first)
  have z := b.mp (Seq.pair (reverseNe n.second.second) s.second.second.second)
  have d : Seq Γ (pack 40 50 55 52) :=
    Seq.pair u.first (Seq.pair x (Seq.pair Seq.top z))
  exact d.intro.intro.intro.intro.proof

def change23 : Rule Three.facts (imp (pack 10 50 51 52)
    (imp (LimitCodes.update 23 10 3) (imp (query 40 23 55) (pack 40 50 51 55)))) := by
  let Γ := [query 40 23 55,LimitCodes.update 23 10 3,pack 10 50 51 52,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak.weak.weak
  have s : Seq Γ (pack 10 50 51 52) := Seq.top.weak.weak
  have u : Seq Γ (LimitCodes.update 23 10 3) := Seq.top.weak
  have n := h.second.second.second.second
  have a : Seq Γ (imp (conj (neg (eq 20 23)) (query 10 20 50)) (query 40 20 50)) :=
    (u.second.inst 20 (by decide)).inst 50 (by decide)
  have b : Seq Γ (imp (conj (neg (eq 21 23)) (query 10 21 51)) (query 40 21 51)) :=
    (u.second.inst 21 (by decide)).inst 51 (by decide)
  have x := a.mp (Seq.pair n.second.first s.second.first)
  have y := b.mp (Seq.pair n.second.second s.second.second.first)
  have d : Seq Γ (pack 40 50 51 55) :=
    Seq.pair u.first (Seq.pair x (Seq.pair y Seq.top))
  exact d.intro.intro.intro.intro.proof

def domain : Rule (pack 10 50 51 52)
    (conj (mem 50 3) (conj (mem 51 3) (mem 52 3))) := by
  have h : Seq [pack 10 50 51 52] (pack 10 50 51 52) := Seq.top
  have a : Seq [pack 10 50 51 52] (imp (query 10 20 50) (mem 50 3)) :=
    (h.first.second.inst 20 (by decide)).inst 50 (by decide)
  have b : Seq [pack 10 50 51 52] (imp (query 10 21 51) (mem 51 3)) :=
    (h.first.second.inst 21 (by decide)).inst 51 (by decide)
  have c : Seq [pack 10 50 51 52] (imp (query 10 23 52) (mem 52 3)) :=
    (h.first.second.inst 23 (by decide)).inst 52 (by decide)
  exact (Seq.pair (a.mp h.second.first)
    (Seq.pair (b.mp h.second.second.first) (c.mp h.second.second.second))).intro.proof

def chooseValue : Rule (maps 40 6 3)
    (all 54 (imp (mem 54 6) (ex 55 (query 40 54 55)))) := by
  let Γ := [mem 54 6,maps 40 6 3]
  let p := conj (query 40 54 37) (all 38 (imp (query 40 54 38) (eq 37 38)))
  have h : Seq Γ (maps 40 6 3) := Seq.top.weak
  have d : Seq Γ (ex 37 p) := (h.first.second.inst 54 (by decide)).mp Seq.top
  have first : Rule p (query 40 54 37) := (Seq.top (p:=p) (Γ:=[])).first.intro.proof
  have q : Seq Γ (ex 37 (query 40 54 37)) :=
    (Seq.mp.liftTree (Stage.liftEx 37 first)).mp d
  have v : Seq Γ (ex 55 (query 40 54 55)) := Alpha.convert q (by decide)
  exact (Seq.gen 54 v.intro (fresh (by decide))).intro.proof

def get20 : Rule Three.facts (imp (maps 40 6 3) (ex 55 (query 40 20 55))) := by
  let Γ := [maps 40 6 3,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak
  have m : Seq Γ (maps 40 6 3) := Seq.top
  have d : Seq Γ (imp (mem 20 6) (ex 55 (query 40 20 55))) :=
    ((Seq.mp.liftTree chooseValue).mp m).inst 20 (by decide)
  exact (d.mp h.second.first).intro.intro.proof

def get21 : Rule Three.facts (imp (maps 40 6 3) (ex 55 (query 40 21 55))) := by
  let Γ := [maps 40 6 3,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak
  have m : Seq Γ (maps 40 6 3) := Seq.top
  have d : Seq Γ (imp (mem 21 6) (ex 55 (query 40 21 55))) :=
    ((Seq.mp.liftTree chooseValue).mp m).inst 21 (by decide)
  exact (d.mp h.second.second.first).intro.intro.proof

def get23 : Rule Three.facts (imp (maps 40 6 3) (ex 55 (query 40 23 55))) := by
  let Γ := [maps 40 6 3,Three.facts]
  have h : Seq Γ Three.facts := Seq.top.weak
  have m : Seq Γ (maps 40 6 3) := Seq.top
  have d : Seq Γ (imp (mem 23 6) (ex 55 (query 40 23 55))) :=
    ((Seq.mp.liftTree chooseValue).mp m).inst 23 (by decide)
  exact (d.mp h.second.second.second.first).intro.intro.proof

#print axioms change20
#print axioms change21
#print axioms change23
#print axioms domain
#print axioms get20
#print axioms get21
#print axioms get23
end LTF.C.Hilbert.C2.Triple
