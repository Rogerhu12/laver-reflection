import LTF.UG1.AbsoluteTags

/-! Constructors preserve membership in the smaller ambient set.
A common proof covers every binary constructor, including the
disjunction of the two atomic tags. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

def atom := imp (neg (binary 0 51 52 53)) (binary 1 51 52 53)
def unary := tag 2 51 53
def arrow := binary 3 51 52 53
def univ := binary 4 51 52 53
def two (a b f : Nat) (p : Formula) := all 51 (all 52 (all 53
  (imp (conj (mem 51 a) (conj (mem 52 b) p)) (mem 53 f))))
def one (a f : Nat) (p : Formula) := all 51 (all 53
  (imp (conj (mem 51 a) p) (mem 53 f)))
def grammar (n f : Nat) := conj (two n n f atom) (conj (one f f unary)
  (conj (two f f f arrow) (two n f f univ)))

private def ax := ambient 30
private def law (p : Formula) := imp (points 51 52) (checked p 53)

private def atomLaw : Rule ax (law atom) := by
  let Δ := [points 51 52,ax]
  have h : Seq Δ ax := Seq.top.weak
  have x := ((Seq.mp.liftTree (binaryAbs 0 (by decide +kernel))).mp h).spec.spec.spec.mp
    (Seq.top : Seq Δ (points 51 52))
  have y := ((Seq.mp.liftTree (binaryAbs 1 (by decide +kernel))).mp h).spec.spec.spec.mp
    (Seq.top : Seq Δ (points 51 52))
  let a := binary 0 51 52 53
  let b := binary 1 51 52 53
  have u : Seq Δ (imp atom (conj (mem 53 30) (Rel atom 30))) := by
    have k : Seq (atom::Δ) atom := Seq.top
    have i : Seq (atom::Δ) (mem 53 30) := by
      let Θ := neg (mem 53 30)::atom::Δ
      have n : Seq Θ (neg (mem 53 30)) := Seq.top
      have t : Seq Θ (neg a) := Seq.deny (x.first.weak.weak.weak.mp Seq.top).first n.weak
      exact Seq.raa (y.first.weak.weak.mp (k.weak.mp t)).first n
    have j : Seq (atom::Δ) (Rel atom 30) := by
      let Θ := neg (Rel a 30)::atom::Δ
      have n : Seq Θ (neg (Rel a 30)) := Seq.top
      have t : Seq Θ (neg a) := Seq.deny (x.first.weak.weak.weak.mp Seq.top).second n.weak
      exact Seq.intro (y.first.weak.weak.mp (k.weak.mp t)).second
    exact (Seq.pair i j).intro
  have v : Seq Δ (imp (mem 53 30) (imp (Rel atom 30) atom)) := by
    let Θ := [neg a,Rel atom 30,mem 53 30,points 51 52,ax]
    have i : Seq Θ (mem 53 30) := Seq.top.weak.weak
    have k : Seq Θ (Rel atom 30) := Seq.top.weak
    have n : Seq Θ (neg (Rel a 30)) :=
      Seq.deny ((x.second.weak.weak.weak.mp i).weak.mp Seq.top) Seq.top.weak
    exact ((y.second.weak.weak.weak.mp i).mp (k.mp n)).intro.intro.intro
  exact (Seq.pair u v).intro.intro.proof


private def arg (x : Nat) := imp (mem x 60) (mem x 30)
private def inSet (x : Nat) := imp (mem x 61) (mem x 30)
private def lower := [mem 60 30,ax]
private def higher := [points 60 61,ax]

private def input51 : Seq lower (arg 51) := by
  have h : Seq lower ax := Seq.top.weak
  have x : Seq lower (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    h.first.inst 60 (by decide +kernel)
  exact (x.mp Seq.top).inst 51 (by decide +kernel)
private def input52 : Seq lower (arg 52) := by
  have h : Seq lower ax := Seq.top.weak
  have x : Seq lower (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    h.first.inst 60 (by decide +kernel)
  exact (x.mp Seq.top).inst 52 (by decide +kernel)

private def left51 : Seq higher (arg 51) :=
  (input51.intro.intro.weak.weak.mp Seq.top.weak).mp Seq.top.first
private def left52 : Seq higher (arg 52) :=
  (input52.intro.intro.weak.weak.mp Seq.top.weak).mp Seq.top.first
private def right51 : Seq higher (inSet 51) := by
  have h : Seq higher ax := Seq.top.weak
  have x : Seq higher (imp (mem 61 30) (all 41 (imp (mem 41 61) (mem 41 30)))) :=
    h.first.inst 61 (by decide +kernel)
  exact (x.mp Seq.top.second).inst 51 (by decide +kernel)
private def right52 : Seq higher (inSet 52) := by
  have h : Seq higher ax := Seq.top.weak
  have x : Seq higher (imp (mem 61 30) (all 41 (imp (mem 41 61) (mem 41 30)))) :=
    h.first.inst 61 (by decide +kernel)
  exact (x.mp Seq.top.second).inst 52 (by decide +kernel)

private def seedAtom : Seq lower (two 60 60 30 atom) := by
  let p := conj (mem 51 60) (conj (mem 52 60) atom)
  let Δ := p::lower
  have h : Seq Δ ax := Seq.top.weak.weak
  have v : Seq Δ p := Seq.top
  have x : Seq Δ (arg 51) := input51.weak
  have y : Seq Δ (arg 52) := input52.weak
  have r := ((((Seq.mp.liftTree atomLaw).mp h).mp (Seq.pair (x.mp v.first) (y.mp v.second.first))).first.mp v.second.second).first
  have s := Seq.gen 53 r.intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 s (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def liftAtom : Seq higher (iff (two 60 60 61 atom) (Rel (two 60 60 61 atom) 30)) := by
  let p := conj (mem 51 60) (conj (mem 52 60) atom)
  let q := two 60 60 61 atom
  have h : Seq higher ax := Seq.top.weak
  have d := ((Seq.mp.liftTree atomLaw).mp h)
  have k : Seq higher (imp q (Rel q 30)) := by
    let Δ := Rel p 30::mem 53 30::mem 52 30::mem 51 30::q::higher
    have v : Seq Δ (Rel p 30) := Seq.top
    have r : Seq Δ q := Seq.top.weak.weak.weak.weak
    have u : Seq Δ (points 51 52) := Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
    have z := ((d.weak.weak.weak.weak.weak.mp u).second.mp Seq.top.weak).mp v.second.second
    have l := r.spec.spec.spec.mp (Seq.pair v.first (Seq.pair v.second.first z))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact l.intro
  have m : Seq higher (imp (Rel q 30) q) := by
    let Δ := p::Rel q 30::higher
    have v : Seq Δ p := Seq.top
    have r : Seq Δ (Rel q 30) := Seq.top.weak
    have i := left51.weak.weak.mp v.first
    have j := left52.weak.weak.mp v.second.first
    have z := (d.weak.weak.mp (Seq.pair i j)).first.mp v.second.second
    have l := (((r.spec.mp i).spec.mp j).spec.mp z.first).mp
      (Seq.pair v.first (Seq.pair v.second.first z.second))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    exact l.intro
  exact Seq.pair k m

private def seedNeg : Seq lower (one 30 30 unary) := by
  let p := conj (mem 51 30) unary
  let Δ := p::lower
  have h : Seq Δ ax := Seq.top.weak.weak
  have v : Seq Δ p := Seq.top
  have r := ((((Seq.mp.liftTree (tagAbs 2 (by decide +kernel))).mp h).spec.spec.mp v.first).first.mp v.second).first
  have s := Seq.gen 53 r.intro (fresh (by decide +kernel))
  exact Seq.gen 51 s (fresh (by decide +kernel))

private def liftNeg : Seq higher (iff (one 61 61 unary) (Rel (one 61 61 unary) 30)) := by
  let p := conj (mem 51 61) unary
  let q := one 61 61 unary
  have h : Seq higher ax := Seq.top.weak
  have d := ((Seq.mp.liftTree (tagAbs 2 (by decide +kernel))).mp h).spec.spec
  have k : Seq higher (imp q (Rel q 30)) := by
    let Δ := Rel p 30::mem 53 30::mem 51 30::q::higher
    have v : Seq Δ (Rel p 30) := Seq.top
    have r : Seq Δ q := Seq.top.weak.weak.weak
    have u : Seq Δ (mem 51 30) := Seq.top.weak.weak
    have z := ((d.weak.weak.weak.weak.mp u).second.mp Seq.top.weak).mp v.second
    have l := r.spec.spec.mp (Seq.pair v.first z)
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact l.intro
  have m : Seq higher (imp (Rel q 30) q) := by
    let Δ := p::Rel q 30::higher
    have v : Seq Δ p := Seq.top
    have r : Seq Δ (Rel q 30) := Seq.top.weak
    have i := right51.weak.weak.mp v.first
    have z := (d.weak.weak.mp i).first.mp v.second
    have l := ((r.spec.mp i).spec.mp z.first).mp
      (Seq.pair v.first z.second)
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    exact l.intro
  exact Seq.pair k m

private def seedImp : Seq lower (two 30 30 30 arrow) := by
  let p := conj (mem 51 30) (conj (mem 52 30) arrow)
  let Δ := p::lower
  have h : Seq Δ ax := Seq.top.weak.weak
  have v : Seq Δ p := Seq.top
  have r := ((((Seq.mp.liftTree (binaryAbs 3 (by decide +kernel))).mp h).spec.spec.spec.mp (Seq.pair v.first v.second.first)).first.mp v.second.second).first
  have s := Seq.gen 53 r.intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 s (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def liftImp : Seq higher (iff (two 61 61 61 arrow) (Rel (two 61 61 61 arrow) 30)) := by
  let p := conj (mem 51 61) (conj (mem 52 61) arrow)
  let q := two 61 61 61 arrow
  have h : Seq higher ax := Seq.top.weak
  have d := ((Seq.mp.liftTree (binaryAbs 3 (by decide +kernel))).mp h).spec.spec.spec
  have k : Seq higher (imp q (Rel q 30)) := by
    let Δ := Rel p 30::mem 53 30::mem 52 30::mem 51 30::q::higher
    have v : Seq Δ (Rel p 30) := Seq.top
    have r : Seq Δ q := Seq.top.weak.weak.weak.weak
    have u : Seq Δ (points 51 52) := Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
    have z := ((d.weak.weak.weak.weak.weak.mp u).second.mp Seq.top.weak).mp v.second.second
    have l := r.spec.spec.spec.mp (Seq.pair v.first (Seq.pair v.second.first z))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact l.intro
  have m : Seq higher (imp (Rel q 30) q) := by
    let Δ := p::Rel q 30::higher
    have v : Seq Δ p := Seq.top
    have r : Seq Δ (Rel q 30) := Seq.top.weak
    have i := right51.weak.weak.mp v.first
    have j := right52.weak.weak.mp v.second.first
    have z := (d.weak.weak.mp (Seq.pair i j)).first.mp v.second.second
    have l := (((r.spec.mp i).spec.mp j).spec.mp z.first).mp
      (Seq.pair v.first (Seq.pair v.second.first z.second))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    exact l.intro
  exact Seq.pair k m

private def seedAll : Seq lower (two 60 30 30 univ) := by
  let p := conj (mem 51 60) (conj (mem 52 30) univ)
  let Δ := p::lower
  have h : Seq Δ ax := Seq.top.weak.weak
  have v : Seq Δ p := Seq.top
  have x : Seq Δ (arg 51) := input51.weak
  have r := ((((Seq.mp.liftTree (binaryAbs 4 (by decide +kernel))).mp h).spec.spec.spec.mp (Seq.pair (x.mp v.first) v.second.first)).first.mp v.second.second).first
  have s := Seq.gen 53 r.intro (fresh (by decide +kernel))
  exact Seq.gen 51 (Seq.gen 52 s (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def liftAll : Seq higher (iff (two 60 61 61 univ) (Rel (two 60 61 61 univ) 30)) := by
  let p := conj (mem 51 60) (conj (mem 52 61) univ)
  let q := two 60 61 61 univ
  have h : Seq higher ax := Seq.top.weak
  have d := ((Seq.mp.liftTree (binaryAbs 4 (by decide +kernel))).mp h).spec.spec.spec
  have k : Seq higher (imp q (Rel q 30)) := by
    let Δ := Rel p 30::mem 53 30::mem 52 30::mem 51 30::q::higher
    have v : Seq Δ (Rel p 30) := Seq.top
    have r : Seq Δ q := Seq.top.weak.weak.weak.weak
    have u : Seq Δ (points 51 52) := Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
    have z := ((d.weak.weak.weak.weak.weak.mp u).second.mp Seq.top.weak).mp v.second.second
    have l := r.spec.spec.spec.mp (Seq.pair v.first (Seq.pair v.second.first z))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact l.intro
  have m : Seq higher (imp (Rel q 30) q) := by
    let Δ := p::Rel q 30::higher
    have v : Seq Δ p := Seq.top
    have r : Seq Δ (Rel q 30) := Seq.top.weak
    have i := left51.weak.weak.mp v.first
    have j := right52.weak.weak.mp v.second.first
    have z := (d.weak.weak.mp (Seq.pair i j)).first.mp v.second.second
    have l := (((r.spec.mp i).spec.mp j).spec.mp z.first).mp
      (Seq.pair v.first (Seq.pair v.second.first z.second))
    apply Seq.intro
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    exact l.intro
  exact Seq.pair k m

def generated : Rule (ambient 30) (all 60 (imp (mem 60 30) (grammar 60 30))) := by
  have h := Seq.pair seedAtom (Seq.pair seedNeg (Seq.pair seedImp seedAll))
  exact (Seq.gen 60 h.intro (fresh (by decide +kernel))).intro.proof

def grammarAbs : Rule (ambient 30) (all 60 (all 61 (imp (points 60 61)
    (iff (grammar 60 61) (Rel (grammar 60 61) 30))))) := by
  have f : Seq higher (imp (grammar 60 61) (Rel (grammar 60 61) 30)) := by
    have k : Seq (grammar 60 61::higher) (grammar 60 61) := Seq.top
    exact Seq.intro (Seq.pair (liftAtom.first.weak.mp k.first)
      (Seq.pair (liftNeg.first.weak.mp k.second.first)
        (Seq.pair (liftImp.first.weak.mp k.second.second.first)
          (liftAll.first.weak.mp k.second.second.second))))
  have g : Seq higher (imp (Rel (grammar 60 61) 30) (grammar 60 61)) := by
    have k : Seq (Rel (grammar 60 61) 30::higher) (Rel (grammar 60 61) 30) := Seq.top
    exact Seq.intro (Seq.pair (liftAtom.second.weak.mp k.first)
      (Seq.pair (liftNeg.second.weak.mp k.second.first)
        (Seq.pair (liftImp.second.weak.mp k.second.second.first)
          (liftAll.second.weak.mp k.second.second.second))))
  have v := Seq.gen 61 (Seq.pair f g).intro (fresh (by decide +kernel))
  exact (Seq.gen 60 v (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
