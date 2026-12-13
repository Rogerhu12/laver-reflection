import LTF.U1.Boundary
import LTF.U1.Adjunction
import LTF.C.MemberTest

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelRange.lean. -/
/-! The range calculation for the restriction to a rank level.
The independent image question asks for the value of j at Vγ itself. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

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
    (((((Seq.mp.liftTree inject).inst 16 (by decide)).inst 37 (by decide)).inst 38
      (by decide)).inst 62 (by decide)).inst 63 (by decide)
  have d : Seq Γ (graph 60 61) := Seq.top.weak
  let body := conj (mem 37 61) (op 16 37 38)
  have u : Seq Γ (imp (mem 16 60) (ex 37 (ex 38 body))) := d.first.inst 16 (by decide)
  have z : Seq Γ (mem 62 61) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let p := conj (mem 16 60) (op 16 62 63)
    have a : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (u.weak.mp a.first) _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    have c : Seq (body::ex 38 body::p::Γ) body := Seq.top
    have e := (k.weak.weak.weak.mp c.second).mp a.second.weak.weak
    exact eqMove e.first c.first rfl
  exact z.intro.intro.proof

def inputAt := Tree.generalize 60 (Tree.generalize 61
  (Tree.generalize 62 (Tree.generalize 63 domain)))

end LTF.UG2.Arity
