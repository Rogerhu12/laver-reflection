import LTF.UG1.FixedCore

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384

open Ordered (op)
open AtomicClause (bundle lang sat₀ sat₁)
open Limit (eqn)

private def binary (n : Nat) := ex 14 (conj (op 14 51 52)
  (ex 15 (conj (SyntaxTags.label n) (op 53 15 14))))

private def existsE : Tree (ex 53 (binary 0)) := by
  let d := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have a : Seq [] (ex 14 (op 14 51 52)) :=
    Limit.fastRename (((Seq.mp.liftTree d).inst 51 (by decide +kernel)).inst 52 (by decide +kernel)) (by decide +kernel)
  have b : Seq [] (ex 53 (op 53 15 14)) :=
    Limit.fastRename (((Seq.mp.liftTree d).inst 15 (by decide +kernel)).inst 14 (by decide +kernel)) (by decide +kernel)
  have z : Seq [] (ex 53 (binary 0)) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree (SyntaxTags.labelExists 0)) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 53 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact z.proof

private def guard := conj (mem 51 6) (conj (mem 52 6) (binary 0))
private def test (p : Formula) := all 51 (all 52 (all 53 (imp guard p)))
private def formed := test (mem 53 7)
private def rows (v t : Nat) := all 10 (imp (maps 10 6 v)
  (test (eqn 53 (eqAtom 51 52) v t 10)))
private def grammar : Rule lang formed := by
  have h : Seq [lang] lang := Seq.top
  let raw := all 51 (all 52 (all 53 (imp (conj (mem 51 6) (conj (mem 52 6)
    (imp (neg (binary 0)) (binary 1)))) (mem 53 7))))
  have r : Seq [lang] raw := Limit.fastRename h.first.first (by decide +kernel)
  have a : Seq [lang] formed := by
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    have y : Seq [guard,lang] guard := Seq.top
    exact r.spec.spec.spec.weak.mp (Seq.pair y.first
      (Seq.pair y.second.first (Seq.intro (Seq.boom y.second.second.weak Seq.top))))
  exact a.intro.proof

private def rows3 : Rule sat₀ (rows 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have s : Seq Γ (maps 10 6 3) := Seq.top
  have u : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    Limit.fastRename s (by decide +kernel)
  have a : Seq Γ (test (eqn 53 (eqAtom 51 52) 3 8 10)) :=
    Limit.fastRename (h.second.spec.mp u).first (by decide +kernel)
  exact (Seq.gen 10 a.intro (fresh (by decide +kernel))).intro.proof

private def rows4 : Rule sat₁ (rows 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have s : Seq Γ (maps 10 6 4) := Seq.top
  have u : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    Limit.fastRename s (by decide +kernel)
  have a : Seq Γ (test (eqn 53 (eqAtom 51 52) 4 9 10)) :=
    Limit.fastRename (h.second.spec.mp u).first (by decide +kernel)
  exact (Seq.gen 10 a.intro (fresh (by decide +kernel))).intro.proof

def equality : Rule bundle makeE := by
  let Γ := [binary 0,conj (mem 51 6) (mem 52 6),bundle]
  have h : Seq Γ bundle := Seq.top.weak.weak
  have p : Seq Γ (conj (mem 51 6) (mem 52 6)) := Seq.top.weak
  have g : Seq Γ guard := Seq.pair p.first (Seq.pair p.second Seq.top)
  have m := ((Seq.mp.liftTree grammar).mp h.first).spec.spec.spec.mp g
  have a : Seq Γ (law 3 8 53 (eqAtom 51 52)) := by
    have y := (Seq.mp.liftTree rows3).mp h.second.first
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((y.spec.weak.mp Seq.top).spec.spec.spec.mp g.weak)
  have b : Seq Γ (law 4 9 53 (eqAtom 51 52)) := by
    have y := (Seq.mp.liftTree rows4).mp h.second.second.first
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((y.spec.weak.mp Seq.top).spec.spec.spec.mp g.weak)
  have v : Seq [conj (mem 51 6) (mem 52 6),bundle] (ex 53 (node 53 (eqAtom 51 52))) :=
    Seq.obtainEx (Seq.mp.liftTree existsE)
      (Seq.witness 53 (Seq.pair m (Seq.pair a b))) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 51 (Seq.gen 52 v.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Fixed
