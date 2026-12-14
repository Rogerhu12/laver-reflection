import LTF.U1.Boundary
import LTF.U1.Adjunction
import LTF.C.MemberTest
import LTF.C.FastAlpha

/-! The range calculation for the restriction to a rank level.
The independent image question asks for the value of j at Vγ itself. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

def graph (f d : Nat) := conj
  (all 36 (imp (mem 36 f) (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38))))))
  (Coordinate.total f d)
def agreesOn (f g d : Nat) := all 37 (imp (mem 37 d)
  (all 38 (iff (query f 37 38) (query g 37 38))))
def image := query 86 30 91
def original := read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)
def localMap := conj (graph 53 30) (agreesOn 53 86 30)
def inside := conj (mem 30 84) (all 37 (imp (mem 37 30) (mem 37 84)))

def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : Alpha.check 80 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 80 p q e)).mp d

def fastConvert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (e : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q e)).mp d

def existsAt {Γ : List Formula} {p : Formula} {i : Nat} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def inject := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
  (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))

def domainAt (f d i v : Nat) := imp (graph f d) (imp (query f i v) (mem i d))

private def domain : Tree (domainAt 60 61 62 63) := by
  let Γ := [query 60 62 63,graph 60 61]
  have k : Seq Γ (imp (op 16 37 38) (imp (op 16 62 63) (conj (eq 37 62) (eq 38 63)))) :=
    (((((Seq.mp.liftTree inject).inst 16 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38
      (by decide +kernel)).inst 62 (by decide +kernel)).inst 63 (by decide +kernel)
  have d : Seq Γ (graph 60 61) := Seq.top.weak
  let body := conj (mem 37 61) (op 16 37 38)
  have u : Seq Γ (imp (mem 16 60) (ex 37 (ex 38 body))) := d.first.inst 16 (by decide +kernel)
  have z : Seq Γ (mem 62 61) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (mem 16 60) (op 16 62 63)
    have a : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (u.weak.mp a.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have c : Seq (body::ex 38 body::p::Γ) body := Seq.top
    have e := (k.weak.weak.weak.mp c.second).mp a.second.weak.weak
    exact eqMove e.first c.first rfl
  exact z.intro.intro.proof

def inputAt := Tree.generalize 60 (Tree.generalize 61
  (Tree.generalize 62 (Tree.generalize 63 domain)))

def contained : Rule layered inside := by
  have h : Seq [layered] layered := Seq.top
  have r := h.first.second.first
  let rank := ((conj OpenB.low OpenB.domainStage).change 1 82).change 3 84
  have u : Seq [layered] (imp rank (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst 82
      (by decide +kernel)).inst 84 (by decide +kernel)
  have p : Seq [layered] rank := fastConvert (Seq.pair r.first r.second.second.second.second.first)
    (by decide +kernel)
  have t := u.mp p
  have b := h.second.second.second.second
  have a : Seq [layered] (imp (mem 91 84) (all 41 (imp (mem 41 91) (mem 41 84)))) :=
    t.inst 91 (by decide +kernel)
  have w : Seq [layered] (imp (mem 30 91) (mem 30 84)) := (a.mp b.second).inst 30 (by decide +kernel)
  have m := w.mp b.first
  have c : Seq [layered] (imp (mem 30 84) (all 41 (imp (mem 41 30) (mem 41 84)))) :=
    t.inst 30 (by decide +kernel)
  have s : Seq [layered] inside := Seq.pair m (Alpha.convert (c.mp m) (by decide +kernel))
  exact s.intro.proof

def restriction : Rule restricts localMap := by
  have h : Seq [restricts] restricts := Seq.top
  have f : Seq [restricts] (graph 53 30) := fastConvert h.first (by decide +kernel)
  let t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have x : Seq [restricts] (iff (query 53 37 38) (Descent.edge 53 37 38)) :=
    (((Seq.mp.liftTree t).inst 53 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38 (by decide +kernel)
  have y : Seq [restricts] (iff (query 86 37 38) (Descent.edge 86 37 38)) :=
    (((Seq.mp.liftTree t).inst 86 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38 (by decide +kernel)
  have u : Seq [restricts] (imp (mem 37 30)
      (all 96 (iff (Descent.edge 53 37 96) (Descent.edge 86 37 96)))) :=
    h.second.inst 37 (by decide +kernel)
  have c : Seq [mem 37 30,restricts] (iff (Descent.edge 53 37 38) (Descent.edge 86 37 38)) :=
    (u.weak.mp Seq.top).inst 38 (by decide +kernel)
  have l := Seq.intro (y.second.weak.weak.mp (c.first.weak.mp (x.first.weak.weak.mp Seq.top)))
  have r := Seq.intro (x.second.weak.weak.mp (c.second.weak.mp (y.first.weak.weak.mp Seq.top)))
  have a := Seq.gen 38 (Seq.pair l r) (clearSlots (by decide +kernel))
  exact (Seq.pair f (Seq.gen 37 a.intro (clearSlots (by decide +kernel)))).intro.proof

private def testAt := imp (conj (query 86 36 37) image) (iff (mem 36 30) (mem 37 91))

def membership : Rule original testAt := by
  let p := ((OpenB.elementary.change 5 86).change 3 84).change 4 85
  have h : Seq [original] original := Seq.top
  have r : Seq [original] p :=
    fastConvert h (by decide +kernel)
  let t := Tree.generalize 5 (Tree.generalize 3 (Tree.generalize 4 MemberTest.members))
  have a : Seq [original] (imp p (CriticalMove.members.change 5 86)) :=
    (((Seq.mp.liftTree t).inst 86 (by decide +kernel)).inst 84
      (by decide +kernel)).inst 85 (by decide +kernel)
  have z : Seq [original] testAt :=
    ((((a.mp r).inst 36 (by decide +kernel)).inst 30 (by decide +kernel)).inst 37 (by decide +kernel)).inst 91 (by decide +kernel)
  exact z.intro.proof

/-- Membership transfer uses j on Vγ and the actual restriction on x.
In particular the range bound applies to every lookup in graph 53. -/
def range : Rule restricted (imp image (Tuple.maps 53 30 91)) := by
  let Γ := [image,restricted]
  have h : Seq Γ restricted := Seq.top.weak
  have a := (Seq.mp.liftTree restriction).mp h.second.second
  have b := (Seq.mp.liftTree membership).mp h.first.first.second.second.first
  have d : Seq Γ (domainAt 53 30 36 37) :=
    ((((Seq.mp.liftTree inputAt).inst 53 (by decide +kernel)).inst 30 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have u : Seq Γ (imp (mem 36 30) (all 38 (iff (query 53 36 38) (query 86 36 38)))) :=
    a.second.inst 36 (by decide +kernel)
  have m := (d.mp a.first).weak.mp Seq.top
  have e : Seq (query 53 36 37::Γ) (iff (query 53 36 37) (query 86 36 37)) :=
    (u.weak.mp m).inst 37 (by decide +kernel)
  have y := (b.weak.mp (Seq.pair (e.first.mp Seq.top) Seq.top.weak)).first.mp m
  have z := Seq.gen 36 (Seq.gen 37 y.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (Seq.pair a.first z).intro.intro.proof

end LTF.UG1.Rel
