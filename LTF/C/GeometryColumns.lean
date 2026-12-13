import LTF.C.GuardedGeometry

/-! Use one column witness and one coordinate graph to form a ticket.
The generator is selected with the very same data used in its ticket. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Stage (g elt column)
open CommonRank (coords)
open Descent (R)
open Height (segments)
open IdentityDiagonal (rankData)

set_option maxRecDepth 8192
private theorem freshHere {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def both (y : Nat) := conj (column y) (coords y)
private def out (y : Nat) := ex R (ex segments (both y))
private def freeColumn : Tree (imp rankData (imp Stage.total
    (all 115 (imp (elt 115) (out 115))))) := by
  let Γ := [elt 115,Stage.total,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have t : Seq Γ Stage.total := Seq.top.weak
  have s := (Seq.mp.liftTree RankFamily.coordinate).mp h
  have u := ((Seq.mp.liftTree ColumnSet.build).mp t).mp Seq.top
  have w : Seq Γ (out 115) := by
    apply Seq.obtainEx u _ (freshHere (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx s.weak _ (freshHere (by decide +kernel)) (by decide +kernel)
    exact Seq.witness R (Seq.witness segments (Seq.pair Seq.top.weak Seq.top))
  exact (Seq.gen 115 w.intro (freshHere (by decide +kernel))).intro.intro.proof

private def issued (y : Nat) := conj (elt y) (both y)
private def nameColumn : Rule (issued 41) (ex 115 RankColumns.selected) := by
  let p := all 115 (neg RankColumns.selected)
  have t : Seq [p,issued 41] p := Seq.top
  have k : Seq [p,issued 41] (neg (issued 41)) := t.inst 41 (by decide +kernel)
  exact (Seq.deny Seq.top.weak k).intro.proof

private def nameGenerator : Rule (issued g) (ex 115 RankColumns.selected) := by
  let p := all 115 (neg RankColumns.selected)
  have t : Seq [p,issued g] p := Seq.top
  have k : Seq [p,issued g] (neg (issued g)) := t.inst g (by decide +kernel)
  exact (Seq.deny Seq.top.weak k).intro.proof

private def supply : Rule ready (all 115 (imp (elt 115) (out 115))) := by
  have h : Seq [ready] ready := Seq.top
  have d := (Seq.mp.liftTree rank).mp h.first.first
  have t := (Seq.mp.liftTree total).mp h
  exact (((Seq.mp.liftTree freeColumn).mp d).mp t).intro.proof

private theorem noR : ready.occurs R = false := by decide +kernel
private theorem noSegments : ready.occurs segments = false := by decide +kernel
private theorem noIndex : ready.occurs 41 = false := by decide +kernel

def family : Rule ready (Stage.allColumns ticket) := by
  let Γ := [elt 41,ready]
  have r : Seq Γ ready := Seq.top.weak
  have a : Seq Γ (imp (elt 41) (out 41)) :=
    ((Seq.mp.liftTree supply).mp r).inst 41 (by decide +kernel)
  let Δ := both 41::Γ
  have b : Seq Δ (both 41) := Seq.top
  have x := (Seq.mp.liftTree nameColumn).mp (Seq.pair Seq.top.weak b)
  have d : Seq Δ (ex R (ex segments (conj (column 41) ticket))) :=
    Seq.witness R (Seq.witness segments (Seq.pair b.first (Seq.pair r.weak x)))
  have w := (Height.unpack [R,segments] d (by
    simp only [List.all_cons,List.all_nil,Bool.and_true,Γ,noR,noSegments]
    decide +kernel)).intro.mp (a.mp Seq.top)
  exact (Seq.gen 41 w.intro (by simp [Fresh,noIndex])).intro.proof

def chooseG (generator : Rule carrierData (elt g)) : Rule ready (ex R (ex segments selected)) := by
  have h : Seq [ready] ready := Seq.top
  have e := (Seq.mp.liftTree generator).mp h.first.first
  have a : Seq [ready] (imp (elt g) (out g)) :=
    ((Seq.mp.liftTree supply).mp h).inst g (by decide +kernel)
  have b : Seq [both g,ready] (both g) := Seq.top
  have x := (Seq.mp.liftTree nameGenerator).mp (Seq.pair e.weak b)
  have d : Seq [both g,ready] (ex R (ex segments selected)) :=
    Seq.witness R (Seq.witness segments (Seq.pair (Seq.pair h.weak x) b))
  have w := (Height.unpack [R,segments] d (by
    simp only [List.all_cons,List.all_nil,Bool.and_true,noR,noSegments]
    decide +kernel)).intro.mp (a.mp e)
  exact w.intro.proof

def familyStep (interpolate : Rule ticket request)
    (agree : Rule interpolationBody Height.compatible) : Rule ready (Stage.allColumns Stage.localData) := by
  have c : Seq [conj (column 41) ticket] (conj (column 41) ticket) := Seq.top
  have p := Seq.pair c.first ((Seq.mp.liftTree (localStep interpolate agree)).mp c.second)
  have a := Stage.liftEx R (Stage.liftEx segments p.intro.proof)
  have w : Seq [ready] (Stage.allColumns ticket) := ⟨family⟩
  exact (Seq.gen 41 (Seq.intro ((Seq.mp.liftTree a).mp (w.spec.weak.mp Seq.top)))
    (by simp [Fresh,noIndex])).intro.proof

#check family
#print axioms family
#check chooseG
#print axioms chooseG
#check familyStep
#print axioms familyStep
end LTF.C.Hilbert.C2.Geometry
