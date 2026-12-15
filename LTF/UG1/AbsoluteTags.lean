import LTF.UG1.AbsoluteNumbers
import LTF.C.BoundedGraph


namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

open SyntaxTags (label)

def tag (k a p : Nat) := ex 15 (conj (label k) (op p 15 a))
def binary (k a b p : Nat) := ex 14 (conj (op 14 a b) (tag k 14 p))
def made (w a b : Nat) := imp (points a b) (checked (op w a b) w)

def construct : Rule (ambient 30) (all 63 (all 64 (all 65 (made 63 64 65)))) := by
  let Δ := [points 64 65,ambient 30]
  have h : Seq Δ (ambient 30) := Seq.top.weak
  have e : Seq Δ (imp (op 16 64 65) (imp (op 63 64 65) (eq 16 63))) := by
    have d := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
      (Tree.generalize 33 BoundedGraph.unique)))
    exact ((((Seq.mp.liftTree d).inst 16 (by decide +kernel)).inst 63 (by decide +kernel)).inst
      64 (by decide +kernel)).inst 65 (by decide +kernel)
  have k : Seq Δ (imp (points 64 65) (query 30 64 65)) :=
    (h.second.second.inst 64 (by decide +kernel)).inst 65 (by decide +kernel)
  have u := ((Seq.mp.liftTree pairs).mp h.first).spec.spec.spec
  have l : Seq Δ (imp (op 63 64 65) (mem 63 30)) := by
    apply Seq.intro
    apply Seq.obtainEx (k.mp Seq.top).weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (mem 16 30) (op 16 64 65)
    have v : Seq (p::op 63 64 65::Δ) p := Seq.top
    exact eqMove ((e.weak.weak.mp v.second).mp Seq.top.weak) v.first rfl
  have x : Seq Δ (checked (op 63 64 65) 63) := by
    apply Seq.pair
    · apply Seq.intro
      have a := l.weak.mp (Seq.top : Seq (op 63 64 65::Δ) (op 63 64 65))
      exact Seq.pair a ((u.weak.mp a).first.mp Seq.top).second
    · exact Seq.intro ((u.weak.mp Seq.top).second.mp Seq.top.weak)
  have t := Seq.gen 65 x.intro (fresh (by decide +kernel))
  exact (Seq.gen 63 (Seq.gen 64 t (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def tagAbs (k : Nat) (small : k ≤ 4) : Rule (ambient 30)
    (all 51 (all 53 (imp (mem 51 30) (checked (tag k 51 53) 53)))) := by
  let Δ := [mem 51 30,ambient 30]
  have h : Seq Δ (ambient 30) := Seq.top.weak
  have l := (Seq.mp.liftTree (labels k small)).mp (Seq.pair h.first h.second.first)
  have g : Seq Δ (made 53 15 51) :=
    ((((Seq.mp.liftTree construct).mp h).inst 53 (by decide +kernel)).inst 15 (by decide +kernel)).inst
      51 (by decide +kernel)
  let p := conj (label k) (op 53 15 51)
  have a : Seq Δ (imp (tag k 51 53) (conj (mem 53 30) (Rel (tag k 51 53) 30))) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by simp [tag,ex,occurs] <;> decide +kernel))
      (by simp [tag,Rel,conj,ex,occurs])
    let Θ := p::tag k 51 53::Δ
    have v : Seq Θ p := Seq.top
    have t := l.first.weak.weak.mp v.first
    have z := (g.weak.weak.mp (Seq.pair t.first Seq.top.weak.weak)).first.mp v.second
    exact Seq.pair z.first (wit t.first (Seq.pair t.second z.second))
  have b : Seq Δ (imp (mem 53 30) (imp (Rel (tag k 51 53) 30) (tag k 51 53))) := by
    let Θ := Rel (tag k 51 53) 30::mem 53 30::Δ
    apply Seq.intro
    apply Seq.intro
    apply unpack (Seq.top : Seq Θ (Rel (tag k 51 53) 30)) _
      (fresh (by simp [Θ,tag,Rel,ex,occurs] <;> decide +kernel)) (by simp [tag,ex,occurs])
    let q := conj (mem 15 30) (Rel p 30)
    have v : Seq (q::Θ) q := Seq.top
    have t := (l.second.weak.weak.weak.mp v.first).mp v.second.first
    have z := ((g.weak.weak.weak.mp (Seq.pair v.first Seq.top.weak.weak.weak)).second.mp
      Seq.top.weak.weak).mp v.second.second
    exact Seq.witness 15 (Seq.pair t z)
  have t := Seq.gen 53 (Seq.pair a b).intro (fresh (by decide +kernel))
  exact (Seq.gen 51 t (fresh (by decide +kernel))).intro.proof

def binaryAbs (k : Nat) (small : k ≤ 4) : Rule (ambient 30)
    (all 51 (all 52 (all 53 (imp (points 51 52) (checked (binary k 51 52 53) 53))))) := by
  let Δ := [points 51 52,ambient 30]
  have h : Seq Δ (ambient 30) := Seq.top.weak
  have l : Seq Δ (made 14 51 52) :=
    ((((Seq.mp.liftTree construct).mp h).inst 14 (by decide +kernel)).inst 51 (by decide +kernel)).inst
      52 (by decide +kernel)
  have g : Seq Δ (imp (mem 14 30) (checked (tag k 14 53) 53)) := by
    have r : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have v := (Seq.mp.liftTree (tagAbs k small)).mp h
    have t : (all 53 (imp (mem 51 30) (checked (tag k 51 53) 53))).change 51 14 =
        all 53 (imp (mem 14 30) (checked (tag k 14 53) 53)) := by
      rcases r with rfl|rfl|rfl|rfl|rfl <;> rfl
    have z := v.inst 14 (by rcases r with rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
    rw [t] at z
    exact z.spec
  let p := conj (op 14 51 52) (tag k 14 53)
  have y := l.mp (Seq.top : Seq Δ (points 51 52))
  have a : Seq Δ (imp (binary k 51 52 53) (conj (mem 53 30) (Rel (binary k 51 52 53) 30))) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by simp [binary,ex,occurs] <;> decide +kernel))
      (by simp [binary,Rel,conj,ex,occurs])
    let Θ := p::binary k 51 52 53::Δ
    have v : Seq Θ p := Seq.top
    have t := y.first.weak.weak.mp v.first
    have z := (g.weak.weak.mp t.first).first.mp v.second
    exact Seq.pair z.first (wit t.first (Seq.pair t.second z.second))
  have b : Seq Δ (imp (mem 53 30) (imp (Rel (binary k 51 52 53) 30)
      (binary k 51 52 53))) := by
    let Θ := Rel (binary k 51 52 53) 30::mem 53 30::Δ
    apply Seq.intro
    apply Seq.intro
    apply unpack (Seq.top : Seq Θ (Rel (binary k 51 52 53) 30)) _
      (fresh (by simp [Θ,binary,Rel,ex,occurs] <;> decide +kernel)) (by simp [binary,ex,occurs])
    let q := conj (mem 14 30) (Rel p 30)
    have v : Seq (q::Θ) q := Seq.top
    have t := (y.second.weak.weak.weak.mp v.first).mp v.second.first
    have z := ((g.weak.weak.weak.mp v.first).second.mp Seq.top.weak.weak).mp v.second.second
    exact Seq.witness 14 (Seq.pair t z)
  have t := Seq.gen 53 (Seq.pair a b).intro (fresh (by decide +kernel))
  exact (Seq.gen 51 (Seq.gen 52 t (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
