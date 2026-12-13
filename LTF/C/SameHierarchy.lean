import LTF.C.RankCompare

/-! Compare entries inside one hierarchy. This uses uniqueness for
equal indices and power inclusion along each strict membership edge. -/
namespace LTF.C.Hilbert.SameHierarchy
open Formula
open EntryCanon (query)
open RankRule (H)
open RankCompare (big)
set_option maxRecDepth 8192

def linear := all 34 (all 35 (imp (conj (mem 34 27) (mem 35 27))
  (imp (neg (imp (neg (mem 34 35)) (eq 34 35))) (mem 35 34))))
def here (i v : Nat) := conj (mem i 27) (query H i v)

private def rise (d i a j b : Nat) := imp (transitive d) (imp (Endpoint.rule H)
  (imp (conj (mem i d) (query H i a)) (imp (conj (mem j d) (query H j b))
    (imp (mem j i) (RankRule.sub b a)))))

private def climb : Tree (rise RankRule.D 1 3 2 5) := by
  let Γ := [mem 2 1,conj (mem 2 RankRule.D) (query H 2 5),
    conj (mem 1 RankRule.D) (query H 1 3),Endpoint.rule H,transitive RankRule.D]
  have t : Seq Γ (transitive RankRule.D) := Seq.top.weak.weak.weak.weak
  have r : Seq Γ RankBridge.raw := Seq.top.weak.weak.weak
  have a : Seq Γ (conj (mem 1 RankRule.D) (query H 1 3)) := Seq.top.weak.weak
  have b : Seq Γ (conj (mem 2 RankRule.D) (query H 2 5)) := Seq.top.weak
  have h : Seq Γ RankStep.conclusion := (Seq.mp.liftTree RankStep.openProof).mp
    (Seq.pair t ((Seq.mp.liftTree RankBridge.rule).mp r))
  have c : Seq Γ (all 21 (all 22 (iff (query H 21 22) (Descent.edge H 21 22)))) :=
    Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have x : Seq Γ (iff (query H 1 3) (Descent.edge H 1 3)) :=
    (c.inst 1 (by decide)).inst 3 (by decide)
  have y : Seq Γ (iff (query H 2 5) (Descent.edge H 2 5)) :=
    (c.inst 2 (by decide)).inst 5 (by decide)
  have u := (h.spec.mp a.first).spec.mp (x.first.mp a.second)
  have v := (u.spec.mp Seq.top).spec.mp (y.first.mp b.second)
  exact v.second.intro.intro.intro.intro.intro.proof

private def general : Seq [] (all 1 (all 3 (all 2 (all 5 (rise 27 1 3 2 5))))) := by
  have v : Seq [] (all RankRule.D (rise RankRule.D 1 3 2 5)) :=
    ⟨.generalize RankRule.D climb⟩
  have u : Seq [] (rise 27 1 3 2 5) := v.inst 27 (by decide)
  exact ⟨.generalize 1 (.generalize 3 (.generalize 2 (.generalize 5 u.proof)))⟩

private def forward : Seq [] (rise 27 35 127 34 126) :=
  (((general.inst 35 (by decide)).inst 127 (by decide)).inst 34 (by decide)).inst 126 (by decide)

private def backward : Seq [] (rise 27 34 126 35 127) :=
  (((general.inst 34 (by decide)).inst 126 (by decide)).inst 35 (by decide)).inst 127 (by decide)

private def equal : Tree (imp big (imp (here 34 126) (imp (here 35 127)
    (imp (eq 34 35) (eq 126 127))))) := by
  let Γ := [eq 34 35,here 35 127,here 34 126,big]
  have e : Seq Γ (eq 34 35) := Seq.top
  have b : Seq Γ (here 35 127) := Seq.top.weak
  have a : Seq Γ (here 34 126) := Seq.top.weak.weak
  have h : Seq Γ big := Seq.top.weak.weak.weak
  have q : Seq Γ (query H 35 126) := eqMove e a.second (by decide)
  have u : Seq Γ (imp (Coordinate.total H 27) (Coordinate.single H 27)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst H (by decide)).inst 27 (by decide)
  have s : Seq Γ (imp (mem 35 27) (Coordinate.singleAt H 35)) :=
    (u.mp h.second.second).inst 35 (by decide)
  have f : Seq Γ (imp (query H 35 126) (imp (query H 35 127) (eq 126 127))) :=
    ((s.mp b.first).inst 126 (by decide)).inst 127 (by decide)
  exact ((f.mp q).mp b.second).intro.intro.intro.intro.proof

/-- If the second coordinate is absent from the first level, the second
level contains both. Slot 16 is specialized only after selecting the levels. -/
def along : Tree (imp (transitive 27) (imp linear (imp big (imp (here 34 126)
    (imp (here 35 127) (imp (mem 15 126) (imp (mem 16 127)
      (imp (neg (mem 16 126)) (mem 15 127))))))))) := by
  let Γ := [neg (mem 16 126),mem 16 127,mem 15 126,here 35 127,here 34 126,
    big,linear,transitive 27]
  have z : Seq Γ (neg (mem 16 126)) := Seq.top
  have y : Seq Γ (mem 16 127) := Seq.top.weak
  have x : Seq Γ (mem 15 126) := Seq.top.weak.weak
  have b : Seq Γ (here 35 127) := Seq.top.weak.weak.weak
  have a : Seq Γ (here 34 126) := Seq.top.weak.weak.weak.weak
  have h : Seq Γ big := Seq.top.weak.weak.weak.weak.weak
  have l : Seq Γ linear := Seq.top.weak.weak.weak.weak.weak.weak
  have t : Seq Γ (transitive 27) := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have f := ((((Seq.mp.liftTree forward.proof).mp t).mp h.first).mp b).mp a
  have g := ((((Seq.mp.liftTree backward.proof).mp t).mp h.first).mp a).mp b
  have k := (((Seq.mp.liftTree equal).mp h).mp a).mp b
  let Δ := neg (mem 15 127)::Γ
  have n : Seq Δ (neg (mem 15 127)) := Seq.top
  have i : Seq Δ (neg (mem 34 35)) := by
    have s : Seq (mem 34 35::Δ) (RankRule.sub 126 127) := f.weak.weak.mp Seq.top
    exact Seq.deny ((s.inst 15 (by decide)).mp x.weak.weak) n.weak
  let p := imp (neg (mem 34 35)) (eq 34 35)
  have j : Seq Δ (neg p) := by
    have u : Seq (p::Δ) p := Seq.top
    have e := k.weak.weak.mp (u.mp i.weak)
    have w : Seq (p::Δ) (mem 15 127) := eqMove e x.weak.weak rfl
    exact Seq.deny w n.weak
  have v := (l.spec.spec.mp (Seq.pair a.first b.first)).weak.mp j
  have m : Seq Δ (mem 16 126) := (g.weak.mp v).spec.mp y.weak
  have d : Seq Γ (mem 15 127) := Seq.raa m z.weak
  exact d.intro.intro.intro.intro.intro.intro.intro.intro.proof

#print axioms along
end LTF.C.Hilbert.SameHierarchy
