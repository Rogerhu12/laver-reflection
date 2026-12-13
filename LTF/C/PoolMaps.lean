import LTF.C.IdentityDiagonal
import LTF.C.HeightCover
import LTF.C.Columns

/-! A map in the pool may have a larger domain than D. Its agreement
with an elementary map on D gives precisely the totality used at a cut.
Keep the other clauses of eligibility where their variables are bound. -/
namespace LTF.C.Hilbert.PoolMaps
open LTF Formula
open Descent (edge A)
open Height (D pool F)
open HeightCover (poolLaw memberData)

def agrees := all 104 (imp (mem 104 D)
  (all 105 (iff (edge 110 104 105) (edge 108 104 105))))
def function := OpenB.read (B.EmbeddingFormula.functionOn (108 : Fin 120) 30)
def totalAt (u : Nat) := all 17 (imp (mem 17 D) (ex 18 (edge u 17 18)))
def clauses (l v m t e : Formula) :=
  conj l (conj v (conj (conj (conj function m) t) e))
def law (l v m t e r : Formula) := poolLaw (clauses l v m t e) agrees r

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def values : Tree (imp function (totalAt 108)) := by
  have h : Seq [function] function := Seq.top
  have d : Seq [function] (Coordinate.total 108 D) :=
    Alpha.convert h.second (by decide +kernel)
  let a := conj (EntryCanon.query 108 36 37)
    (all 38 (imp (EntryCanon.query 108 36 38) (eq 37 38)))
  have g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq [a,mem 36 D,function] (iff (EntryCanon.query 108 36 37) (edge 108 36 37)) :=
    (((Seq.mp.liftTree g).inst 108 (by decide)).inst 36 (by decide)).inst 37 (by decide)
  have s : Seq [mem 36 D,function] (ex 37 (edge 108 36 37)) := by
    apply Seq.obtainEx (d.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (c.first.mp Seq.top.first)
  have b := Seq.gen 36 s.intro (fresh (by decide))
  have y : Seq [function] (totalAt 108) := Alpha.convert b (by decide +kernel)
  exact y.intro.proof

private def inheritValues : Tree (imp function (imp agrees (totalAt 110))) := by
  let Γ := [mem 17 D,agrees,function]
  have f : Seq Γ function := Seq.top.weak.weak
  have h : Seq Γ agrees := Seq.top.weak
  have a : Seq Γ (imp (mem 17 D) (all 105 (iff (edge 110 17 105) (edge 108 17 105)))) :=
    h.inst 17 (by decide)
  have b : Seq Γ (iff (edge 110 17 18) (edge 108 17 18)) := (a.mp Seq.top).inst 18 (by decide)
  have x := ((Seq.mp.liftTree values).mp f).spec.mp Seq.top
  have y : Seq Γ (ex 18 (edge 110 17 18)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    exact Seq.witness 18 (b.second.weak.mp Seq.top)
  exact (Seq.gen 17 y.intro (fresh (by decide))).intro.intro.proof

private def transfer (l v m t e r : Formula) : Tree (imp
    (Height.block [106,107,108] (memberData (clauses l v m t e) agrees r)) (totalAt 110)) := by
  let p := memberData (clauses l v m t e) agrees r
  have h : Seq [p] p := Seq.top
  have x : Seq [p] function := h.first.second.second.second.first.first.first
  have d := ((Seq.mp.liftTree inheritValues).mp x).mp h.second.first
  exact (Height.unpack [106,107,108] d (by decide)).intro.proof

private def renameMap : Tree (imp (all 110 (imp (mem 110 pool) (totalAt 110)))
    HeightFibres.total) := by
  let p := all 110 (imp (mem 110 pool) (totalAt 110))
  have h : Seq [p] p := Seq.top
  exact (Seq.gen F (h.inst F (by decide)) (fresh (by decide))).intro.proof

def total (l v m t e r : Formula) : Tree (imp (law l v m t e r) HeightFibres.total) := by
  let p := law l v m t e r
  have h : Seq [mem 110 pool,p] p := Seq.top.weak
  have x := (Seq.mp.liftTree (transfer l v m t e r)).mp (h.spec.first.mp Seq.top).second
  have z := Seq.gen 110 x.intro (by simp [Fresh,p,law,poolLaw,occurs])
  exact ((Seq.mp.liftTree renameMap).mp z).intro.proof

def shared (l v m t e r : Formula) : Tree (imp (law l v m t e r) (imp (succAt 90 A)
    (imp IdentityDiagonal.rankData (imp ColumnProof.traces (imp HeightFibres.fibres
      (conj Columns.shared HeightCover.bounded)))))) := by
  let Γ := [HeightFibres.fibres,ColumnProof.traces,IdentityDiagonal.rankData,succAt 90 A,law l v m t e r]
  have h : Seq Γ (law l v m t e r) := Seq.top.weak.weak.weak.weak
  have d : Seq Γ IdentityDiagonal.rankData := Seq.top.weak.weak
  have b := ((Seq.mp.liftTree (HeightCover.valueBound (clauses l v m t e) agrees r)).mp h).mp
    Seq.top.weak.weak.weak
  have f := (Seq.mp.liftTree (total l v m t e r)).mp h
  have k : Seq Γ Columns.shared := Seq.pair Seq.top.weak
    (Seq.pair Seq.top (Seq.pair ((Seq.mp.liftTree IdentityDiagonal.cells).mp d) f))
  exact (Seq.pair k b).intro.intro.intro.intro.intro.proof

#check shared
#print axioms shared
end LTF.C.Hilbert.PoolMaps
