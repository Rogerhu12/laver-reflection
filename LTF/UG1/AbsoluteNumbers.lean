import LTF.UG1.AbsoluteNatural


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

private def ax := conj (Endpoint.trans 30) (omega 30)
private def score (x : Nat) (p : Formula) := conj (imp p (natAt x)) (checked p x)
private def up (p : Formula) := neg (all 65 (imp p (neg (succAt 65 15))))

private def bottom : Rule ax (score 15 (label 0)) := by
  have h : Seq [ax] ax := Seq.top
  have t : Seq [ax] (imp (vacuous 15) (natAt 15)) :=
    (Seq.mp.liftTree Induction.natBase).inst 15 (by decide +kernel)
  have v : Seq [ax] (imp (mem 15 30) (iff (vacuous 15) (Rel (vacuous 15) 30))) :=
    ((Seq.mp.liftTree vacuity).mp h.first).inst 15 (by decide +kernel)
  have k : Seq [ax] (checked (natAt 15) 15) := ((Seq.mp.liftTree natural).mp h).inst 15 (by decide +kernel)
  have x : Seq [vacuous 15,ax] (mem 15 30) := (k.first.weak.mp (t.weak.mp Seq.top)).first
  have y := (v.weak.mp x).first.mp (Seq.top : Seq [vacuous 15,ax] (vacuous 15))
  exact (Seq.pair t (Seq.pair (Seq.pair x y).intro (Seq.intro (v.weak.mp Seq.top).second))).intro.proof

private def next (p : Formula) (d : Rule ax (score 65 p))
    (side : (Rel (up p) 30).occurs 65 = false) : Rule ax (score 15 (up p)) := by
  have h : Seq [ax] ax := Seq.top
  have a := (Seq.mp.liftTree d).mp h
  have s : Seq [ax] (imp (points 65 15) (iff (succAt 65 15) (Rel (succAt 65 15) 30))) :=
    (((Seq.mp.liftTree stepAbs).mp h.first).inst 65 (by decide +kernel)).inst 15 (by decide +kernel)
  have n : Seq [ax] (imp (natAt 65) (all 5 (imp (succAt 65 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 65 (by decide +kernel)
  have k : Seq [ax] (checked (natAt 15) 15) := ((Seq.mp.liftTree natural).mp h).inst 15 (by decide +kernel)
  have b : Seq [ax] (imp (up p) (natAt 15)) := by
    apply Seq.intro
    apply Seq.raa _ Seq.top.weak
    apply Seq.gen 65 _ (Fresh.cons (Fresh.cons (fresh (by decide +kernel :
      [ax].all (fun z => !z.occurs 65) = true)) (show (up p).occurs 65 = false by simp [up,occurs]))
      (show (neg (natAt 15)).occurs 65 = false by decide +kernel))
    apply Seq.intro
    let Δ := p::neg (natAt 15)::up p::[ax]
    have t : Seq Δ (imp (succAt 65 15) (natAt 15)) :=
      (n.weak.weak.weak.mp (a.first.weak.weak.weak.mp Seq.top)).inst 15 (by decide +kernel)
    exact Seq.deny (t.weak.mp Seq.top) Seq.top.weak.weak
  have f : Seq [ax] (imp (up p) (conj (mem 15 30) (Rel (up p) 30))) := by
    let Δ := [up p,ax]
    have v : Seq Δ (mem 15 30) := (k.first.weak.mp (b.weak.mp Seq.top)).first
    apply Seq.intro
    apply Seq.pair v
    apply Seq.deny _ Seq.top.weak
    apply Seq.gen 65 _ (Fresh.cons (Fresh.cons (fresh (by decide +kernel : [ax].all
      (fun z => !z.occurs 65) = true)) (by simp [up,occurs]))
      (show (all 65 (imp (mem 65 30) (imp (Rel p 30)
        (neg (Rel (succAt 65 15) 30))))).occurs 65 = false by simp [occurs]))
    apply Seq.intro
    let Θ := p::all 65 (imp (mem 65 30) (imp (Rel p 30) (neg (Rel (succAt 65 15) 30))))::Δ
    have r : Seq Θ (all 65 (imp (mem 65 30) (imp (Rel p 30) (neg (Rel (succAt 65 15) 30))))) :=
      Seq.top.weak
    have y := a.second.first.weak.weak.weak.mp (Seq.top : Seq Θ p)
    have u := (s.weak.weak.weak.mp (Seq.pair y.first v.weak.weak)).first
    exact Seq.deny (u.weak.mp Seq.top) ((r.spec.mp y.first).mp y.second).weak
  have g : Seq [ax] (imp (mem 15 30) (imp (Rel (up p) 30) (up p))) := by
    let Δ := [Rel (up p) 30,mem 15 30,ax]
    apply Seq.intro
    apply Seq.intro
    apply Seq.deny _ Seq.top.weak
    apply Seq.gen 65 _ (Fresh.cons (Fresh.cons (fresh (by decide +kernel :
      [mem 15 30,ax].all (fun z => !z.occurs 65) = true)) side)
      (show (all 65 (imp p (neg (succAt 65 15)))).occurs 65 = false by simp [occurs]))
    apply Seq.intro
    apply Seq.intro
    let Θ := Rel p 30::mem 65 30::all 65 (imp p (neg (succAt 65 15)))::Δ
    have x : Seq Θ (points 65 15) := Seq.pair Seq.top.weak Seq.top.weak.weak.weak.weak
    have t : Seq Θ (all 65 (imp p (neg (succAt 65 15)))) := Seq.top.weak.weak
    have u := (s.weak.weak.weak.weak.weak.mp x).second
    have y := (a.second.second.weak.weak.weak.weak.weak.mp x.first).mp (Seq.top : Seq Θ (Rel p 30))
    exact Seq.deny (u.weak.mp Seq.top) (t.spec.mp y).weak
  exact (Seq.pair b (Seq.pair f g)).intro.proof

private def count (k : Nat) : k ≤ 4 → Rule ax (all 15 (score 15 (label k))) := by
  induction k with
  | zero =>
    intro _
    have v : Seq [ax] (score 15 (label 0)) := ⟨bottom⟩
    exact (Seq.gen 15 v (fresh (by decide +kernel))).intro.proof
  | succ k ih =>
    intro hk
    let p := (label k).change 15 65
    have x : Seq [ax] (score 65 p) := by
      have u : Seq [ax] (all 15 (score 15 (label k))) := ⟨ih (by omega)⟩
      have r : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have w : (score 15 (label k)).change 15 65 = score 65 p := by
        rcases r with rfl|rfl|rfl|rfl <;> rfl
      rw [← w]
      exact u.inst 65 (by rcases r with rfl|rfl|rfl|rfl <;> decide +kernel)
    have v : Seq [ax] (score 15 (up p)) :=
      ⟨next p x.intro.proof (by simp [up,Rel,occurs])⟩
    have w : Seq [ax] (score 15 (label (k+1))) :=
      Limit.fastRename v (by
        have r : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases r with rfl|rfl|rfl|rfl <;> decide +kernel)
    exact (Seq.gen 15 w (fresh (by decide +kernel))).intro.proof

def labels (k : Nat) (small : k ≤ 4) : Rule (conj (Endpoint.trans 30) (omega 30))
    (checked (label k) 15) := by
  have h : Seq [ax] (all 15 (score 15 (label k))) := ⟨count k small⟩
  exact h.spec.second.intro.proof

end LTF.UG1.Absolute.Local
