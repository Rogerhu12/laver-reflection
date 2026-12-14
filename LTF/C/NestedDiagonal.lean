import LTF.C.FirstDiagonal

/-! A diagonal pair is a nonempty set whose members are all singletons
of the tested argument. All inner quantifiers are bounded by the pair
or its members. -/
namespace LTF.C.Hilbert.C2.Geometry.NestedDiagonal
open Formula
open Descent (edge)
open Restriction (unordered)

def diag (s a : Nat) := ex 52 (conj (mem 52 s) (conj (ex 53 (mem 53 52))
  (all 53 (imp (mem 53 52) (conj (mem a 53) (all 54 (imp (mem 54 53) (eq 54 a))))))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def back {Γ : List Formula} {i j : Nat} {p : Formula}
    (e : Seq Γ (eq i j)) (u : Seq Γ (p.change i j)) (h : p.allowed i j = true) : Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) h)).mp e)).mp u

private def contract {Γ : List Formula} {p : Formula}
    (h : Seq Γ (imp (neg p) p)) : Seq Γ p :=
  Seq.raa (h.weak.mp Seq.top) Seq.top

private def twice {Γ : List Formula} {p q : Formula}
    (d : Seq Γ (iff p q)) : Seq Γ (iff p (imp (neg q) q)) :=
  Seq.pair (Seq.intro (Seq.intro (d.first.weak.weak.mp Seq.top.weak)))
    (Seq.intro (d.second.weak.mp (contract Seq.top)))

private def desc (u : Nat) := conj (mem 51 u) (all 54 (imp (mem 54 u) (eq 54 51)))
private def body := conj (mem 52 50) (conj (ex 8 (mem 8 52))
  (all 53 (imp (mem 53 52) (desc 53))))
private def inner := conj (unordered 9 51 51 54) (unordered 52 8 9 53)
private def outer := conj (singleton 8 51 54) (ex 9 inner)
private def raw := conj (mem 52 50) (ex 8 outer)

private def ctx := [inner,outer,raw]

private def fromPair : Seq ctx body := by
  have a : Seq ctx raw := Seq.top.weak.weak
  have b : Seq ctx outer := Seq.top.weak
  have c : Seq ctx inner := Seq.top
  have m : Seq ctx (iff (mem 8 52) (imp (neg (eq 8 8)) (eq 8 9))) :=
    c.second.inst 8 (by decide)
  have u := m.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top))
  have x : Seq ctx (iff (mem 51 8) (eq 51 51)) := b.first.inst 51 (by decide)
  have y : Seq ctx (iff (mem 51 9) (imp (neg (eq 51 51)) (eq 51 51))) :=
    c.first.inst 51 (by decide)
  have l : Seq ctx (desc 8) := Seq.pair (x.second.mp (Seq.ax (.refl 51)))
    (Seq.gen 54 b.first.spec.first (fresh (by decide)))
  have r : Seq ctx (desc 9) := Seq.pair (y.second.mp (Seq.intro (Seq.ax (.refl 51))))
    (Seq.gen 54 (Seq.intro (contract (c.first.spec.first.weak.mp Seq.top))) (fresh (by decide)))
  let Δ := neg (desc 53)::mem 53 52::ctx
  have n : Seq Δ (neg (eq 53 8)) :=
    Seq.deny (back (p:=desc 53) (Seq.top : Seq (eq 53 8::Δ) (eq 53 8))
      l.weak.weak.weak (by decide)) Seq.top.weak
  have e : Seq Δ (eq 53 9) := (c.second.spec.first.weak.weak.mp Seq.top.weak).mp n
  have d : Seq (mem 53 52::ctx) (desc 53) :=
    Seq.raa (back (p:=desc 53) e r.weak.weak (by decide)) Seq.top
  exact Seq.pair a.first (Seq.pair (Seq.witness 8 u)
    (Seq.gen 53 d.intro (fresh (by decide))))

private def forward : Rule raw body := by
  have h : Seq [raw] raw := Seq.top
  have t : Seq [outer,raw] outer := Seq.top
  have a := Seq.obtainEx t.second fromPair (fresh (by decide)) (by decide)
  exact (Seq.obtainEx h.second a (fresh (by decide)) (by decide)).intro.proof

private def identify : Rule (desc 8) (imp (desc 53) (eq 53 8)) := by
  let Γ := [desc 53,desc 8]
  have a : Seq Γ (desc 53) := Seq.top
  have b : Seq Γ (desc 8) := Seq.top.weak
  have x : Seq Γ (imp (mem 2 53) (eq 2 51)) := a.second.inst 2 (by decide)
  have y : Seq Γ (imp (mem 2 8) (eq 2 51)) := b.second.inst 2 (by decide)
  have p : Seq (mem 2 53::Γ) (mem 2 8) :=
    back (p:=mem 2 8) (x.weak.mp Seq.top) b.first.weak (by decide)
  have q : Seq (mem 2 8::Γ) (mem 2 53) :=
    back (p:=mem 2 53) (y.weak.mp Seq.top) a.first.weak (by decide)
  have e : Seq Γ (imp (all 2 (iff (mem 2 53) (mem 2 8))) (eq 53 8)) :=
    ((Seq.ax .ext).inst 53 (by decide)).inst 8 (by decide)
  exact (e.mp (Seq.gen 2 (Seq.pair p.intro q.intro) (fresh (by decide)))).intro.intro.proof

private def rebuild : Seq [mem 8 52,body] raw := by
  let Γ := [mem 8 52,body]
  have m : Seq Γ (mem 8 52) := Seq.top
  have h : Seq Γ body := Seq.top.weak
  have f : Seq Γ (imp (mem 8 52) (desc 8)) := h.second.second.inst 8 (by decide)
  have d := f.mp m
  have x : Seq (eq 54 51::Γ) (mem 54 8) :=
    back (p:=mem 54 8) (Seq.top : Seq (eq 54 51::Γ) (eq 54 51)) d.first.weak (by decide)
  have s : Seq Γ (singleton 8 51 54) :=
    Seq.gen 54 (Seq.pair d.second.spec x.intro) (fresh (by decide))
  have t : Seq Γ (unordered 8 51 51 54) := Seq.gen 54 (twice s.spec) (fresh (by decide))
  have p := (Seq.mp.liftTree identify).mp d
  have y : Seq (eq 53 8::Γ) (mem 53 52) :=
    back (p:=mem 53 52) (Seq.top : Seq (eq 53 8::Γ) (eq 53 8)) m.weak (by decide)
  have v : Seq Γ (iff (mem 53 52) (eq 53 8)) :=
    Seq.pair (Seq.intro (p.weak.mp (h.second.second.spec.weak.mp Seq.top))) y.intro
  have w : Seq Γ (unordered 52 8 8 53) := Seq.gen 53 (twice v) (fresh (by decide))
  let k := all 9 (neg inner)
  have n : Seq (k::Γ) k := Seq.top
  have z : Seq Γ (ex 9 inner) := Seq.deny (Seq.pair t w).weak (n.inst 8 (by decide))
  exact Seq.pair h.first (Seq.witness 8 (Seq.pair s z))

private def reverse : Rule body raw := by
  have h : Seq [body] body := Seq.top
  exact (Seq.obtainEx h.second.first rebuild (fresh (by decide)) (by decide)).intro.proof

def read : Tree (iff (edge 50 51 51) (diag 50 51)) := by
  have a : Seq [edge 50 51 51] (ex 52 raw) := Alpha.convert
    (Seq.top : Seq [edge 50 51 51] (edge 50 51 51)) (by decide +kernel)
  have b : Seq [diag 50 51] (ex 52 body) := Alpha.convert
    (Seq.top : Seq [diag 50 51] (diag 50 51)) (by decide +kernel)
  have x : Seq [edge 50 51 51] (diag 50 51) :=
    Alpha.convert ((Seq.mp.liftTree (Stage.liftEx 52 forward)).mp a) (by decide +kernel)
  have y : Seq [diag 50 51] (edge 50 51 51) :=
    Alpha.convert ((Seq.mp.liftTree (Stage.liftEx 52 reverse)).mp b) (by decide +kernel)
  exact (Seq.pair x.intro y.intro).proof

#check read
#print axioms read
end LTF.C.Hilbert.C2.Geometry.NestedDiagonal
