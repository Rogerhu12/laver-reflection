import LTF.UG3.RisingCode
import LTF.UG3.Cofinal

/-! Nonemptiness and the no-last-member property of a small limit
are absolute between a transitive model and the universe. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Projection (within pack unpack fresh)
open Three (Proves)
set_option maxRecDepth 8192

def limits (i : Nat) := conj (neg (all 33 (neg (mem 33 i)))) (Cofinal.unbounded i)
def nextIn (r i : Nat) := within r 34 (conj (mem 34 i) (mem 33 34))
def boundedLimit (r i : Nat) := conj (within r 33 (mem 33 i))
  (all 33 (imp (mem 33 r) (imp (mem 33 i) (nextIn r i))))

private def forward : Rule (conj (Endpoint.trans 36) (mem 32 36))
    (imp (limits 32) (boundedLimit 36 32)) := by
  let p := conj (Endpoint.trans 36) (mem 32 36)
  let Γ := [limits 32,p]
  have h : Seq Γ p := Seq.top.weak
  have z : Seq Γ (limits 32) := Seq.top
  have t : Seq Γ (imp (mem 32 36) (all 41 (imp (mem 41 32) (mem 41 36)))) :=
    h.first.inst 32 (by decide)
  have a : Seq Γ (imp (mem 33 32) (mem 33 36)) := (t.mp h.second).inst 33 (by decide)
  have b : Seq Γ (imp (mem 34 32) (mem 34 36)) := (t.mp h.second).inst 34 (by decide)
  have y : Seq Γ (within 36 33 (mem 33 32)) := by
    apply Seq.obtainEx z.first _ (fresh (by decide)) (by decide)
    exact pack 33 (a.weak.mp Seq.top) Seq.top
  have x : Seq (mem 33 32::mem 33 36::Γ) (nextIn 36 32) := by
    apply Seq.obtainEx (z.second.spec.weak.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    have e : Seq (conj (mem 34 32) (mem 33 34)::mem 33 32::mem 33 36::Γ)
        (conj (mem 34 32) (mem 33 34)) := Seq.top
    exact pack 34 (b.weak.weak.weak.mp e.first) e
  exact (Seq.pair y (Seq.gen 33 x.intro.intro (fresh (by decide)))).intro.intro.proof

private def reverse : Rule (conj (Endpoint.trans 36) (mem 32 36))
    (imp (boundedLimit 36 32) (limits 32)) := by
  let p := conj (Endpoint.trans 36) (mem 32 36)
  let Γ := [boundedLimit 36 32,p]
  have h : Seq Γ p := Seq.top.weak
  have z : Seq Γ (boundedLimit 36 32) := Seq.top
  have t : Seq Γ (imp (mem 32 36) (all 41 (imp (mem 41 32) (mem 41 36)))) :=
    h.first.inst 32 (by decide)
  have a : Seq Γ (imp (mem 33 32) (mem 33 36)) := (t.mp h.second).inst 33 (by decide)
  have y : Seq Γ (ex 33 (mem 33 32)) := by
    apply Seq.obtainEx (unpack z.first (fresh (by decide))) _ (fresh (by decide)) (by decide)
    have u : Seq (conj (mem 33 36) (mem 33 32)::Γ) (conj (mem 33 36) (mem 33 32)) := Seq.top
    exact Seq.witness 33 u.second
  have x : Seq (mem 33 32::Γ) (ex 34 (conj (mem 34 32) (mem 33 34))) := by
    have d := (z.second.spec.weak.mp (a.weak.mp Seq.top)).mp Seq.top
    apply Seq.obtainEx (unpack d (fresh (by decide))) _ (fresh (by decide)) (by decide)
    let b := conj (mem 34 36) (conj (mem 34 32) (mem 33 34))
    have u : Seq (b::mem 33 32::Γ) b := Seq.top
    exact Seq.witness 34 u.second
  exact (Seq.pair y (Seq.gen 33 x.intro (fresh (by decide)))).intro.intro.proof

def absolute : Tree (all 36 (all 32 (imp (conj (Endpoint.trans 36) (mem 32 36))
    (iff (limits 32) (boundedLimit 36 32))))) := by
  have a : Seq [conj (Endpoint.trans 36) (mem 32 36)] (imp (limits 32) (boundedLimit 36 32)) :=
    ⟨forward⟩
  have b : Seq [conj (Endpoint.trans 36) (mem 32 36)] (imp (boundedLimit 36 32) (limits 32)) :=
    ⟨reverse⟩
  exact .generalize 36 (.generalize 32 (Seq.pair a b).intro.proof)

private theorem n32 : Three.Name 32 := by unfold Three.Name; decide
private theorem n33 : Three.Name 33 := by unfold Three.Name; decide
private theorem n34 : Three.Name 34 := by unfold Three.Name; decide

private def limitCode : Proves (boundedLimit 3 32) (boundedLimit 4 32) := by
  have a := Three.atom 33 32 n33 n32
  have b := Three.andBoth (Three.atom 34 32 n34 n32) (Three.atom 33 34 n33 n34) (by repeat' first | decide | constructor)
  have c := Three.choose 34 n34 b (by repeat' first | decide | constructor)
  have d := Three.combine a c (by repeat' first | decide | constructor)
  have e := Three.bind 33 n33 d (by repeat' first | decide | constructor)
  exact Three.andBoth (Three.choose 33 n33 a (by repeat' first | decide | constructor)) e (by repeat' first | decide | constructor)

private def rawLimit : Rule (conj OpenB.elementary Three.pairs)
    (imp (boundedLimit 3 32) (boundedLimit 4 42)) := by
  let p := conj OpenB.elementary Three.pairs
  have h : Seq [p] p := Seq.top
  have a := ((Seq.mp.liftTree (Three.transfer limitCode
    (by repeat' first | decide | constructor))).mp h).first
  exact a.intro.proof

def applyLimit : Rule guarded (imp (boundedLimit 3 32) (boundedLimit 4 42)) := by
  have h : Seq [guarded] guarded := Seq.top
  let p := h.second
  have d := Seq.pair h.first (Seq.pair p.first (Seq.pair p.second.first
    (Seq.pair p.second.second p.second.second)))
  have f := ((Seq.mp.liftTree (Δ:=[guarded]) (.generalize 34 (.generalize 44 rawLimit))).inst 33
    (by decide +kernel)).inst 43 (by decide +kernel)
  exact (f.mp d).intro.proof

end LTF.UG3.Ascent
