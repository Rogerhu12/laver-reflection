import LTF.C.BeforeClosure
import LTF.C.IdentityAction

/-! The proof of closure uses the same output of Separation as the
height descent proof. In particular it does not assume a total table
or the existence of a column of such a table. -/
namespace LTF.C.Hilbert.C2.Geometry.Before
open Formula
open Descent (I A H edge)
open Height (T D K cut segments)
open Stage (elt mul)
open CommonRank (coords acts)
set_option maxRecDepth 8192

private theorem free {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def goal := ex 112 (conj (elt 112) (mul 3 115 112))
private def basis := conj traces (conj SegmentQuery.bounds (conj (ColumnProof.law 115) (elt 115)))

private def applyCut : Seq [cut.defining,Height.data,basis] goal := by
  let Γ := [cut.defining,Height.data,basis]
  have h : Seq Γ Height.data := Seq.top.weak
  have b : Seq Γ basis := Seq.top.weak.weak
  have both := ((Seq.mp.liftTree Height.traceFacts.intro.intro.proof).mp h.second).mp
    (Seq.top : Seq Γ cut.defining)
  have t := ((Seq.mp.liftTree ColumnProof.carried).mp b.first).mp h.second.first
  have a := (((Seq.mp.liftTree ColumnProof.action).mp b.second.first).mp h.second.first).mp
    (Seq.pair both.first both.second.second)
  have m := (((Seq.mp.liftTree ColumnProof.readLaw).mp b.second.second.first).mp
    (Seq.pair t b.second.second.second)).second.mp a
  let r := Tree.generalize 3 (Tree.generalize Height.F ColumnProof.carried)
  have u : Seq Γ (imp traces (imp (conj (Height.clean T)
      (conj (mem K Height.pool) (Height.describes D T K))) (elt T))) :=
    ((Seq.mp.liftTree r).inst T (by decide)).inst K (by decide)
  have e := (u.mp b.first).mp (Seq.pair both.first (Seq.pair h.second.second.first both.second.first))
  let n := all 112 (neg (conj (elt 112) (mul 3 115 112)))
  have z : Seq (n::Γ) n := Seq.top
  exact Seq.deny (Seq.pair e m).weak (z.inst T (by decide))

private def fromData : Rule basis (imp (Height.block Height.names Height.data) goal) := by
  have d : Seq [Height.data,basis] goal := Seq.obtainEx (separationAt cut) applyCut
    (free (by decide +kernel)) (by decide)
  exact (Height.unpack Height.names d (by decide +kernel)).intro.intro.proof

private def args := conj (elt 3) (elt 115)
private def atHeight := conj (mem 1 A) (edge H 3 1)

private def haveHeight : Rule carrierData (imp (elt 3) (ex 1 atHeight)) := by
  have c : Seq [elt 3,carrierData] carrierData := Seq.top.weak
  have h : Seq [elt 3,carrierData] (imp (elt 3) (ex 0 (conj (mem 0 A) (edge H 3 0)))) :=
    ((Seq.mp.liftTree cover).mp c).inst 3 (by decide)
  exact (Alpha.convert (h.mp Seq.top) (q:=ex 1 atHeight) (by decide +kernel)).intro.intro.proof

private def other (p : Rule input Height.interpolation) :
    Rule products (imp args (imp (neg (eq 3 I)) goal)) := by
  let Γ := [neg (eq 3 I),args,products]
  have h : Seq Γ products := Seq.top.weak.weak
  have e : Seq Γ args := Seq.top.weak
  have z : Seq Γ (neg (eq 3 I)) := Seq.top
  have r := (Seq.mp.liftTree rank).mp h.first
  have st := (Seq.mp.liftTree RankStages.derive).mp r
  have m := ((Seq.mp.liftTree haveHeight).mp h.first).mp e.first
  have w := (Seq.mp.liftTree RankFamily.coordinate).mp r
  have v : Seq Γ goal := by
    apply Seq.obtainEx w _ (free (by decide +kernel)) (by decide)
    have x : Seq (coords 115::Γ) (coords 115) := Seq.top
    have b := (((Seq.mp.liftTree RankColumns.translate).mp st.weak).mp h.second.weak).mp x
    have c : Seq (coords 115::Γ) (LevelQuery.cells D) := (Seq.mp.liftTree IdentityDiagonal.cells).mp r.weak
    have q := ((Seq.mp.liftTree SegmentQuery.fromCells).mp c).mp b.second
    have u := (Seq.mp.liftTree fromData).mp
      (Seq.pair h.first.second.first.weak (Seq.pair q (Seq.pair b.first e.second.weak)))
    have f := (Seq.mp.liftTree p).mp
      (Seq.pair h.first.weak (Seq.witness 115 (Seq.pair e.second.weak x)))
    apply Seq.obtainEx m.weak _ (free (by decide +kernel)) (by decide)
    have y : Seq (atHeight::coords 115::Γ) atHeight := Seq.top
    exact u.weak.mp (f.spec.spec.weak.mp (Seq.pair y.first (Seq.pair z.weak.weak y.second)))
  exact v.intro.intro.intro.proof

private def left : Rule products (imp args (imp (eq 3 I) goal)) := by
  let Γ := [eq 3 I,args,products]
  have h : Seq Γ products := Seq.top.weak.weak
  have e : Seq Γ args := Seq.top.weak
  have u : Seq Γ (eq 3 I) := Seq.top
  have l := (Seq.mp.liftTree IdAction.leftUnit).mp h
  have a : Seq Γ (imp (elt 115) (mul I 115 115)) := l.inst 115 (by decide)
  have m : Seq Γ (mul 3 115 115) :=
    Seq.raa (a.mp e.second).weak (eqMove u.weak Seq.top (by decide))
  let n := all 112 (neg (conj (elt 112) (mul 3 115 112)))
  have z : Seq (n::Γ) n := Seq.top
  exact (Seq.deny (Seq.pair e.second m).weak (z.inst 115 (by decide))).intro.intro.intro.proof

private def output := ex 112 (conj (elt 112) (acts 3 115 112))
private def raw := all 3 (all 115 (imp args output))

private def supply (p : Rule input Height.interpolation) : Rule products raw := by
  let Γ := [args,products]
  have h : Seq Γ products := Seq.top.weak
  have e : Seq Γ args := Seq.top
  have l := ((Seq.mp.liftTree left).mp h).mp e
  have r := ((Seq.mp.liftTree (other p)).mp h).mp e
  have w : Seq Γ goal := Seq.raa (r.weak.mp
    (Seq.deny (l.weak.weak.mp Seq.top) Seq.top.weak)) Seq.top
  have law : Seq Γ (imp args (all 112 (iff (mul 3 115 112) (acts 3 115 112)))) :=
    (h.second.inst 3 (by decide +kernel)).inst 115 (by decide +kernel)
  have d : Seq Γ output := by
    apply Seq.obtainEx w _ (free (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 112 (Seq.pair Seq.top.first ((law.mp e).spec.first.weak.mp Seq.top.second))
  have a := Seq.gen 115 d.intro (free (by decide +kernel))
  exact (Seq.gen 3 a (free (by decide +kernel))).intro.proof

def closure (p : Rule input Height.interpolation) : Rule products onCarrier := by
  have h : Seq [products] raw := ⟨supply p⟩
  have v := (h.inst 110 (by decide +kernel)).inst 111 (by decide +kernel)
  have a := Seq.gen 111 v (free (by decide +kernel))
  exact (Seq.gen 110 a (free (by decide +kernel))).intro.proof

#check closure
#print axioms closure
end LTF.C.Hilbert.C2.Geometry.Before
