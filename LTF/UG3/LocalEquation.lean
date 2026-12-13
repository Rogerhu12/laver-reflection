import LTF.UG3.RankLogic

/-! The rank rule has an unbounded universal quantifier over x.
Its left side bounds x by the recorded level. The right side bounds
x by subset closure applied to an earlier recorded level. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same)
open EntryCanon (query)
open RankRule (sub)
set_option maxRecDepth 8192

private def earlier := conj (mem 2 1) (conj (query 52 2 13) (sub 15 13))
private def test := ex 2 (ex 13 earlier)
private def clause := all 15 (iff (mem 15 3) test)

private def inDomain : Rule laws (imp earlier (twoPoints 200 2 13)) := by
  let Γ := [earlier,laws]
  have h : Seq Γ laws := Seq.top.weak
  have p : Seq Γ earlier := Seq.top
  have t : Seq Γ (coordinateTest 200 (query 52 2 13) 2 13) :=
    (h.second.inst 2 (by decide)).inst 13 (by decide)
  exact (t.first.mp p.second.first).first.intro.intro.proof

private def subsetTest : Rule (Endpoint.trans 200) (imp (mem 15 200)
    (sameIn 200 (sub 15 13))) := by
  let Γ := [mem 15 200,Endpoint.trans 200]
  have u : Space Γ 200 := room Seq.top.weak
  have t : Seq Γ (imp (mem 16 15) (mem 16 200)) := u.down Seq.top
  have d : Same Γ 200 (sub 15 13) :=
    Relativize.underAll (Relativize.member 200 16 15) (Relativize.member 200 16 13) t (fresh (by decide))
  exact d.intro.intro.proof

private def sameTest : Rule laws (imp (mem 15 200) (sameIn 200 test)) := by
  let Γ := [mem 15 200,laws]
  let Δ := mem 13 200::mem 2 200::Γ
  have h : Seq Γ laws := Seq.top.weak
  have a := ((Seq.mp.liftTree subsetTest).mp h.first.first).mp Seq.top
  have t : Seq Γ (coordinateTest 200 (query 52 2 13) 2 13) :=
    (h.second.inst 2 (by decide)).inst 13 (by decide)
  have e : Same Δ 200 (query 52 2 13) := sameAt t.weak.weak Seq.top.weak Seq.top
  have s : Same Δ 200 earlier := Relativize.both (Relativize.member 200 2 1)
    (Relativize.both e.weak a.weak.weak.weak.weak)
  have y := exBoth ((Seq.mp.liftTree inDomain).mp h) s (fresh (by decide)) (fresh (by decide))
  exact y.intro.intro.proof

private def boundedTest : Rule laws (imp test (mem 15 200)) := by
  let Γ := [test,laws]
  have h : Seq Γ laws := Seq.top.weak
  have d := (Seq.mp.liftTree inDomain).mp h
  have t : Seq Γ (imp (mem 13 200) (imp (sub 15 13) (mem 15 200))) :=
    (h.first.second.inst 13 (by decide)).inst 15 (by decide)
  have y : Seq Γ (mem 15 200) := by
    apply Seq.obtainEx (Seq.top : Seq Γ test) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have p : Seq (earlier::ex 13 earlier::Γ) earlier := Seq.top
    exact (t.weak.weak.mp (d.weak.weak.mp p).second).mp p.second.second
  exact y.intro.intro.proof

private def sameClause : Rule laws (imp (mem 3 200) (sameIn 200 clause)) := by
  let Γ := [mem 3 200,laws]
  have h : Seq Γ laws := Seq.top.weak
  have d : Seq Γ (imp (mem 15 3) (mem 15 200)) := (room h.first.first).down Seq.top
  have e := (Seq.mp.liftTree boundedTest).mp h
  have b := boundIff d e (fresh (by decide))
  have t : Same (mem 15 200::Γ) 200 test := ((Seq.mp.liftTree sameTest).mp h.weak).mp Seq.top
  have a : Same Γ 200 clause := Relativize.universal
    (Relativize.equivalence (Relativize.member 200 15 3) t) b (fresh (by decide))
  exact a.intro.intro.proof

def ruleTest : Rule laws (sameIn 200 (Endpoint.rule 52)) := by
  let Γ := [laws]
  have h : Seq Γ laws := Seq.top
  have t : Seq Γ (coordinateTest 200 (query 52 1 3) 1 3) :=
    (h.second.inst 1 (by decide)).inst 3 (by decide)
  have x : Seq Γ (imp (query 52 1 3) (twoPoints 200 1 3)) :=
    Seq.intro (t.first.weak.mp Seq.top).first
  let Δ := mem 3 200::mem 1 200::Γ
  have a : Same Δ 200 (query 52 1 3) := sameAt t.weak.weak Seq.top.weak Seq.top
  have c : Same Δ 200 clause :=
    ((Seq.mp.liftTree sameClause).mp h.weak.weak).mp Seq.top
  exact (allBoth x a c.weak (fresh (by decide)) (fresh (by decide))).intro.proof

end LTF.UG3.Inward.Ranks
