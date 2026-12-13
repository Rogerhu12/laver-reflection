import LTF.C.ColumnProof

/-! A single representative and its value at gamma suffice for
coverage. Only the bound and the value are projected from eligibility.
The parameters p, q and r retain the other clauses under their binders. -/
namespace LTF.C.Hilbert.HeightCover
open Formula
open Descent (edge H A)
open Height (clean describes D gamma pool)
open HeightFibres (representation fibre fibres)
open ColumnProof (represents traces)

private def hasValue := conj (mem 112 A) (edge 111 gamma 112)
def bounded := all 111 (imp (mem 111 pool) (ex 112 hasValue))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ctx := [Stage.elt 41,bounded,traces,fibres]
private def goal := ex 0 (conj (mem 0 A) (edge H 41 0))

private def atTrace : Seq ctx goal := by
  have f : Seq ctx fibres := Seq.top.weak.weak.weak
  have t : Seq ctx traces := Seq.top.weak.weak
  have b : Seq ctx bounded := Seq.top.weak
  have e : Seq ctx (iff (Stage.elt 41) (conj (clean 41) (ex 111 (represents 41)))) :=
    t.inst 41 (by decide)
  have k : Seq ctx (iff (edge H 41 112) (fibre 41 112)) := (f.inst 41 (by decide)).spec
  have r := e.first.mp Seq.top
  apply Seq.obtainEx r.second _ (fresh (by decide)) (by decide)
  have m : Seq (represents 41::ctx) (represents 41) := Seq.top
  apply Seq.obtainEx (b.spec.weak.mp m.first) _ (fresh (by decide)) (by decide)
  let Δ := hasValue::represents 41::ctx
  have a : Seq Δ hasValue := Seq.top
  have w : Seq Δ (representation 41 111 112) := Seq.pair m.first.weak (Seq.pair m.second.weak a.second)
  have d := k.second.weak.weak.mp (Seq.pair r.first.weak.weak (Seq.witness 111 w))
  let p := all 0 (neg (conj (mem 0 A) (edge H 41 0)))
  have n : Seq (p::Δ) p := Seq.top
  exact Seq.deny (Seq.pair a.first d).weak (n.inst 112 (by decide))

def cover : Tree (imp fibres (imp traces (imp bounded Stage.covered))) :=
  (Seq.gen 41 atTrace.intro (fresh (by decide))).intro.intro.intro.proof

def memberData (p q r : Formula) :=
  conj (conj (imp (neg (mem 106 90)) (eq 106 90)) p)
    (conj q (conj (edge 110 gamma 106) r))
def poolLaw (p q r : Formula) := all 110 (iff (mem 110 pool)
  (conj (mem 110 84) (Height.block [106,107,108] (memberData p q r))))
private def found := ex 112 (conj (mem 112 A) (edge 110 gamma 112))
private def bounded110 := all 110 (imp (mem 110 pool) found)

private def renameMap : Tree (imp bounded110 bounded) := by
  have b : Seq [bounded110] bounded110 := Seq.top
  exact (Seq.gen 111 (b.inst 111 (by decide)) (fresh (by decide))).intro.proof

private def readHeight (p q r : Formula) : Tree (imp (succAt 90 A)
    (imp (Height.block [106,107,108] (memberData p q r)) found)) := by
  let Γ := [memberData p q r,succAt 90 A]
  have a : Seq Γ (memberData p q r) := Seq.top
  have b : Seq Γ (succAt 90 A) := Seq.top.weak
  have s : Seq Γ (iff (mem 106 A) (imp (neg (mem 106 90)) (eq 106 90))) :=
    b.inst 106 (by decide)
  have d : Seq Γ found := by
    let n := all 112 (neg (conj (mem 112 A) (edge 110 gamma 112)))
    have t : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (s.second.mp a.first.first) a.second.second.first).weak
      (t.inst 106 (by decide))
  exact (Height.unpack [106,107,108] d (by decide)).intro.intro.proof

def valueBound (p q r : Formula) : Tree (imp (poolLaw p q r) (imp (succAt 90 A) bounded)) := by
  let Γ := [mem 110 pool,succAt 90 A,poolLaw p q r]
  have l : Seq Γ (poolLaw p q r) := Seq.top.weak.weak
  have d := (l.spec.first.mp Seq.top).second
  have z := ((Seq.mp.liftTree (readHeight p q r)).mp Seq.top.weak).mp d
  have y := Seq.gen 110 z.intro (by simp [Fresh,poolLaw,occurs,
    show (succAt 90 A).occurs 110 = false by decide])
  exact ((Seq.mp.liftTree renameMap).mp y).intro.intro.proof

def coverFromPool (p q r : Formula) : Tree (imp (poolLaw p q r) (imp (succAt 90 A)
    (imp traces (imp fibres Stage.covered)))) := by
  let Γ := [fibres,traces,succAt 90 A,poolLaw p q r]
  have l : Seq Γ (poolLaw p q r) := Seq.top.weak.weak.weak
  have b := ((Seq.mp.liftTree (valueBound p q r)).mp l).mp Seq.top.weak.weak
  exact ((((Seq.mp.liftTree cover).mp Seq.top).mp Seq.top.weak).mp b).intro.intro.intro.intro.proof

end LTF.C.Hilbert.HeightCover
