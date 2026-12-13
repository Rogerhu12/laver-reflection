import LTF.UP1.Append

/-! The domain of an iteration of length zero has exactly one index.
Its graph is the singleton of a Kuratowski pair. -/
namespace LTF.UP1.Singleton
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural graph named total single)
open Ordered (op)
open EntryCanon (query)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def input := conj (vacuous 156) (natural 111)
private def pair := op 61 156 111
private def box := Restriction.unordered 65 61 61 67
private def ctx := [box,pair,input]

private def cell : Seq ctx (query 65 156 111) := by
  have b : Seq ctx box := Seq.top
  have p : Seq ctx pair := Seq.top.weak
  have u : Seq ctx (iff (mem 61 65) (imp (neg (eq 61 61)) (eq 61 61))) :=
    b.inst 61 (by decide)
  have m := u.second.mp (Seq.intro (Seq.ax (.refl 61)))
  let t := all 16 (neg (conj (mem 16 65) (op 16 156 111)))
  apply Seq.deny (Seq.pair m p).weak
  exact (Seq.top : Seq (t::ctx) t).inst 61 (by decide)

private def uniqueAt : Seq ctx (single 65 156 111) := by
  have b : Seq ctx box := Seq.top
  have k : Seq ctx (iff (mem 16 65) (imp (neg (eq 16 61)) (eq 16 61))) :=
    b.inst 16 (by decide)
  apply Seq.gen 41 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let c := conj (mem 16 65) (op 16 156 41)
  let Γ := c::query 65 156 41::ctx
  have z : Seq Γ c := Seq.top
  have p : Seq Γ pair := Seq.top.weak.weak.weak
  have e : Seq Γ (eq 16 61) :=
    Seq.raa ((k.first.weak.weak.mp z.first).weak.mp Seq.top) Seq.top
  have a : Seq Γ (op 61 156 41) := eqMove e z.second (by decide)
  have inj := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have t : Seq Γ (imp (op 61 156 41) (imp (op 61 156 111)
      (conj (eq 156 156) (eq 41 111)))) :=
    (((((Seq.mp.liftTree inj).inst 61 (by decide)).inst 156 (by decide)).inst 41
      (by decide)).inst 156 (by decide)).inst 111 (by decide)
  exact ((t.mp a).mp p).second

private def totality : Seq ctx (total 65 156) := by
  let v := conj (query 65 156 40) (single 65 156 40)
  have u : Seq ctx (ex 40 v) := by
    apply Seq.deny (Seq.pair cell uniqueAt).weak
    let t := all 40 (neg v)
    exact (Seq.top : Seq (t::ctx) t).inst 111 (by decide)
  apply Seq.gen 39 _ (fresh (by decide))
  apply Seq.intro
  let Γ := le 39 156::ctx
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have e : Seq Γ (eq 39 156) :=
    (Seq.top : Seq Γ (le 39 156)).mp (h.first.inst 39 (by decide))
  exact eqMove (reverse e) u.weak (by decide)

private def naming : Seq ctx (named 65 156) := by
  apply Seq.gen 39 _ (fresh (by decide))
  apply Seq.intro
  let Γ := mem 39 65::ctx
  have h : Seq Γ input := Seq.top.weak.weak.weak
  have b : Seq Γ box := Seq.top.weak
  have p : Seq Γ pair := Seq.top.weak.weak
  have k : Seq Γ (iff (mem 39 65) (imp (neg (eq 39 61)) (eq 39 61))) :=
    b.inst 39 (by decide)
  have e : Seq Γ (eq 39 61) := Seq.raa ((k.first.mp Seq.top).weak.mp Seq.top) Seq.top
  have u : Seq Γ (op 39 156 111) := eqMove (reverse e) p (by decide)
  have l : Seq Γ (le 156 156) := Seq.intro (Seq.ax (.refl 156))
  let a := conj (le 156 156) (conj (natural 41) (op 39 156 41))
  have d : Seq Γ (ex 41 a) := by
    apply Seq.deny (Seq.pair l (Seq.pair h.second u)).weak
    let t := all 41 (neg a)
    exact (Seq.top : Seq (t::Γ) t).inst 111 (by decide)
  let v := ex 41 (conj (le 40 156) (conj (natural 41) (op 39 40 41)))
  apply Seq.deny d.weak
  let n := all 40 (neg v)
  exact (Seq.top : Seq (n::Γ) n).inst 156 (by decide)

def empty : Rule (conj (vacuous 156) (natural 111))
    (ex 65 (conj (graph 65 156) (query 65 156 111))) := by
  let t := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have x : Seq [input] (ex 30 (SlotPair.op 30 156 111)) :=
    ((Seq.mp.liftTree t).inst 156 (by decide)).inst 111 (by decide)
  have y : Seq [input] (ex 61 pair) :=
    (Seq.mp.liftTree (Alpha.sound 96 (ex 30 (SlotPair.op 30 156 111)) (ex 61 pair)
      (by decide))).mp x
  have s : Seq [pair,input] (ex 65 box) :=
    Alpha.convert (((Seq.ax .pair).inst 61 (by decide)).inst 61 (by decide)) (by decide)
  have d := Seq.witness 65 (Seq.pair (Seq.pair naming totality) cell)
  have r := Seq.obtainEx s d (fresh (by decide)) (by decide)
  exact (Seq.obtainEx y r (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1.Singleton
