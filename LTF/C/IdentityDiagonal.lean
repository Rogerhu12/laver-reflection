import LTF.C.FixedCut
import LTF.C.Growth

/-! At a diagonal cell of the identity trace, the argument would
belong to itself. Both this argument and the predecessor point in a
right step are in the actual domain rank by the same ordinal inclusion. -/
namespace LTF.C.Hilbert.IdentityDiagonal
open Formula LTF
open Descent (edge I)
open Height (D gamma describes)
open EntryCanon (query)

set_option maxRecDepth 8192

def rankData := conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
  (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
def identity := conj (OpenB.read (B.EmbeddingFormula.functionOn (92 : Fin 100) 30))
  (all 94 (imp (mem 94 D) (edge 92 94 94)))
def inside := all 34 (imp (mem 34 gamma) (mem 34 D))
def fixed := all 36 (imp (mem 36 D) (all 39 (imp (edge 92 36 39) (eq 39 36))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ordinals : Tree (imp (conj OpenB.low OpenB.domainStage)
    (all 34 (imp (mem 34 1) (mem 34 3)))) := by
  have h : Seq [conj OpenB.low OpenB.domainStage] (conj OpenB.low OpenB.domainStage) := Seq.top
  exact ((Seq.mp.liftTree FixedCut.domain).mp h).first.intro.proof

def smallLimit := OpenB.low.change 1 gamma
def smallStage := (OpenB.domainStage.change 1 gamma).change 3 D

def localRank : Tree (imp rankData (conj smallLimit smallStage)) := by
  have h : Seq [rankData] rankData := Seq.top
  have a : Seq [rankData] smallLimit := Alpha.convert h.first (by decide +kernel)
  have b : Seq [rankData] smallStage := (Seq.mp.liftTree (Alpha.sound 64
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30)) smallStage
    (by decide +kernel))).mp h.second
  exact (Seq.pair a b).intro.proof

def level : Tree (imp rankData inside) := by
  have h : Seq [rankData] (conj smallLimit smallStage) := ⟨localRank⟩
  have u : Seq [rankData] (imp (conj smallLimit smallStage) inside) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 ordinals))).inst gamma
      (by decide)).inst D (by decide)
  exact (u.mp h).intro.proof

def cells : Tree (imp rankData (LevelQuery.cells D)) := by
  have h : Seq [rankData] (conj smallLimit smallStage) := ⟨localRank⟩
  have u : Seq [rankData] (imp (conj smallLimit smallStage) (LevelQuery.cells D)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.domainPairs))).inst gamma
      (by decide)).inst D (by decide)
  exact (u.mp h).intro.proof

private def idCtx := [edge 92 36 39,mem 36 D,identity]

def unique : Tree (imp identity fixed) := by
  have h : Seq idCtx identity := Seq.top.weak.weak
  have t : Seq idCtx (Coordinate.total 92 D) := Alpha.convert h.first.second (by decide +kernel)
  have u : Seq idCtx (imp (Coordinate.total 92 D) (Coordinate.single 92 D)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 92 (by decide)).inst D (by decide)
  have s : Seq idCtx (imp (query 92 36 39) (imp (query 92 36 36) (eq 39 36))) :=
    ((u.mp t).spec.mp Seq.top.weak).spec.inst 36 (by decide)
  let c := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have w : Seq idCtx (all 22 (iff (query 92 36 22) (edge 92 36 22))) :=
    ((Seq.mp.liftTree c).inst 92 (by decide)).inst 36 (by decide)
  have x : Seq idCtx (iff (query 92 36 39) (edge 92 36 39)) := w.inst 39 (by decide)
  have y : Seq idCtx (iff (query 92 36 36) (edge 92 36 36)) := w.inst 36 (by decide)
  have f : Seq idCtx (imp (mem 36 D) (edge 92 36 36)) := h.second.inst 36 (by decide)
  have e := (s.mp (x.second.mp Seq.top)).mp (y.second.mp (f.mp Seq.top.weak))
  have z := Seq.gen 39 e.intro (fresh (by decide))
  exact (Seq.gen 36 z.intro (fresh (by decide))).intro.proof

private def ctx := [edge I 16 16,mem 16 gamma,describes D I 92,fixed,inside]
private def seen := conj (edge 92 16 18) (mem 16 18)

private def loop : Seq ctx (mem 16 16) := by
  have h : Seq ctx (describes D I 92) := Seq.top.weak.weak
  have k : Seq ctx fixed := Seq.top.weak.weak.weak
  have j : Seq ctx inside := Seq.top.weak.weak.weak.weak
  have l : Seq ctx (imp (mem 16 gamma) (mem 16 D)) := j.inst 16 (by decide)
  have a := l.mp Seq.top.weak
  have w := Seq.gen 15 h.spec.spec (fresh (by decide))
  have d : Seq ctx (imp (conj (mem 16 D) (mem 16 D))
      (iff (edge I 16 16) (ex 18 seen))) := w.inst 16 (by decide)
  have f : Seq ctx (imp (mem 16 D) (all 39 (imp (edge 92 16 39) (eq 39 16)))) :=
    k.inst 16 (by decide)
  have z : Seq ctx (imp (edge 92 16 18) (eq 18 16)) := (f.mp a).inst 18 (by decide)
  apply Seq.obtainEx ((d.mp (Seq.pair a a)).first.mp Seq.top) _ (fresh (by decide)) (by decide)
  have t : Seq (seen::ctx) seen := Seq.top
  exact eqMove (z.weak.mp t.first) t.second (by decide)

def noDiagonal : Tree (imp inside (imp fixed (imp (describes D I 92) Right.diagonalFree))) := by
  have n : Seq ctx (neg (mem 16 16)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 16 (by decide)
  have r := Seq.deny loop n
  exact (Seq.gen 16 r.intro (fresh (by decide))).intro.intro.intro.proof

def derive : Tree (imp rankData (imp identity (imp (describes D I 92) Right.diagonalFree))) := by
  let Γ := [describes D I 92,identity,rankData]
  have l : Seq Γ rankData := Seq.top.weak.weak
  have k : Seq Γ identity := Seq.top.weak
  have a := (Seq.mp.liftTree level).mp l
  have b := (Seq.mp.liftTree unique).mp k
  exact ((((Seq.mp.liftTree noDiagonal).mp a).mp b).mp Seq.top).intro.intro.intro.proof

#check derive
#print axioms derive
#print axioms cells

end LTF.C.Hilbert.IdentityDiagonal
