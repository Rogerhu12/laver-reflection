import LTF.C.RankCut

/-! Compare two hierarchy equations on the successor of the lower
index. The large graph only needs entries below its top. -/
namespace LTF.C.Hilbert.RankCompare
open Formula
open EntryCanon (query)
open RankRule (H G D)
open Descent (edge)
set_option maxRecDepth 8192

def big := conj (Endpoint.rule H) (conj (query H 27 30) (Coordinate.total H 27))
def minor := conj (succAt 34 D) (conj (Coordinate.total G D)
  (conj (query G 34 126) (Endpoint.rule G)))
def assumptions := conj (transitive 27) (conj (transitive 34) (mem 34 27))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def lookup : Seq [] (all 21 (all 22 (iff (query H 21 22) (edge H 21 22)))) :=
  ⟨Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical)⟩

private def oneEntry : Tree (iff (query H 2 37) (edge H 2 37)) :=
  ((lookup.inst 2 (by decide)).inst 37 (by decide)).proof

private def value : Tree (imp (Coordinate.total H 27)
    (imp (mem 2 27) (ex 13 (edge H 2 13)))) := by
  let Γ := [mem 2 27,Coordinate.total H 27]
  let item := conj (query H 2 37) (all 38 (imp (query H 2 38) (eq 37 38)))
  have h : Seq Γ (Coordinate.total H 27) := Seq.top.weak
  have s : Seq Γ (imp (mem 2 27) (ex 37 item)) := h.inst 2 (by decide)
  have r : Seq Γ (ex 13 (edge H 2 13)) := by
    apply Seq.obtainEx (s.mp Seq.top) _ (fresh (by decide)) (by decide)
    have w : Seq (item::Γ) item := Seq.top
    have e := (Seq.mp.liftTree oneEntry).first.mp w.first
    let p := all 13 (neg (edge H 2 13))
    have n : Seq (p::item::Γ) p := Seq.top
    exact Seq.deny e.weak (n.inst 37 (by decide))
  exact r.intro.intro.proof

/-- Both alternatives in the successor clause give a point below 27. -/
private def included : Tree (imp assumptions (imp (succAt 34 D)
    (imp (mem 2 D) (mem 2 27)))) := by
  let Γ := [mem 2 D,succAt 34 D,assumptions]
  have a : Seq Γ assumptions := Seq.top.weak.weak
  have s : Seq Γ (succAt 34 D) := Seq.top.weak
  have t : Seq Γ (imp (mem 34 27) (all 2 (imp (mem 2 34) (mem 2 27)))) :=
    a.first.inst 34 (by decide)
  have k : Seq Γ (iff (mem 2 D) (imp (neg (mem 2 34)) (eq 2 34))) :=
    s.inst 2 (by decide)
  have b := (t.mp a.second.second).spec
  have n : Seq (neg (mem 2 27)::Γ) (neg (mem 2 34)) :=
    Seq.deny (b.weak.weak.mp Seq.top) Seq.top.weak
  have e := (k.first.mp Seq.top).weak.mp n
  have z : Seq (neg (mem 2 27)::Γ) (neg (mem 2 27)) := Seq.top
  have w : Seq (neg (mem 2 27)::Γ) (neg (mem 34 27)) := eqMove e z (by decide)
  have r : Seq Γ (mem 2 27) := Seq.raa a.second.second.weak w
  exact r.intro.intro.intro.proof

private def totalH : Tree (imp assumptions (imp (succAt 34 D)
    (imp (Coordinate.total H 27) (RankRule.total H 13)))) := by
  let Γ := [Coordinate.total H 27,succAt 34 D,assumptions]
  have a : Seq Γ assumptions := Seq.top.weak.weak
  have s : Seq Γ (succAt 34 D) := Seq.top.weak
  have v : Seq Γ (Coordinate.total H 27) := Seq.top
  have l := ((Seq.mp.liftTree included).mp a).mp s
  have t := (Seq.mp.liftTree value).mp v
  have e := Seq.intro (t.weak.mp (l.weak.mp Seq.top))
  exact (Seq.gen 2 e (fresh (by decide))).intro.intro.intro.proof

private def totalG : Tree (imp (Coordinate.total G D) (RankRule.total G 14)) := by
  let Γ := [Coordinate.total G D]
  let v := Tree.generalize H (Tree.generalize 27 value)
  have u : Seq Γ (imp (Coordinate.total G D) (imp (mem 2 D) (ex 13 (edge G 2 13)))) :=
    ((Seq.mp.liftTree v).inst G (by decide)).inst D (by decide)
  have t : Seq Γ (imp (mem 2 D) (ex 14 (edge G 2 14))) :=
    Alpha.convert (u.mp Seq.top) (by decide +kernel)
  exact (Seq.gen 2 t (fresh (by decide))).intro.proof

private def ruleG : Tree (imp (Endpoint.rule G) (RankRule.rankRule G 4 14)) := by
  have a : Seq [Endpoint.rule G] (imp (Endpoint.rule G) (RankRule.rankRule G 3 13)) :=
    (Seq.mp.liftTree (Tree.generalize H RankBridge.rule)).inst G (by decide)
  have b := Alpha.sound 48 (RankRule.rankRule G 3 13) (RankRule.rankRule G 4 14)
    (by decide +kernel)
  exact ((Seq.mp.liftTree b).mp (a.mp Seq.top)).intro.proof

private def endpoint : Tree (iff (query H 34 126) (edge H 34 126)) :=
  ((lookup.inst 34 (by decide)).inst 126 (by decide)).proof

/-- Read agreement at the actual endpoint of the smaller hierarchy. -/
private def readBack : Tree (imp RankRule.conclusion (imp (mem 34 D)
    (imp (RankRule.total H 13) (imp (query G 34 126) (query H 34 126))))) := by
  let Γ := [query G 34 126,RankRule.total H 13,mem 34 D,RankRule.conclusion]
  have c : Seq Γ RankRule.conclusion := Seq.top.weak.weak.weak
  have m : Seq Γ (mem 34 D) := Seq.top.weak.weak
  have h : Seq Γ (RankRule.total H 13) := Seq.top.weak
  have v : Seq Γ (iff (query G 34 126) (edge G 34 126)) :=
    (Seq.mp.liftTree (Tree.generalize H endpoint)).inst G (by decide)
  have g := v.first.mp Seq.top
  have existsH : Seq Γ (imp (mem 34 D) (ex 13 (edge H 34 13))) := h.inst 34 (by decide)
  have agree : Seq Γ (imp (mem 34 D) (RankRule.agree 34)) := c.inst 34 (by decide)
  have u : Seq Γ (imp (edge H 34 13) (all 4 (imp (edge G 34 4) (eq 13 4)))) :=
    (agree.mp m).inst 13 (by decide)
  have ans : Seq Γ (query H 34 126) := by
    apply Seq.obtainEx (existsH.mp m) _ (fresh (by decide)) (by decide)
    let Δ := edge H 34 13::Γ
    have t : Seq Δ (edge H 34 13) := Seq.top
    have e : Seq Δ (imp (edge G 34 126) (eq 13 126)) :=
      (u.weak.mp t).inst 126 (by decide)
    have y : Seq Δ (edge H 34 126) := eqMove (e.mp g.weak) t (by decide)
    exact (Seq.mp.liftTree endpoint).second.mp y
  exact ans.intro.intro.intro.intro.proof

def align : Tree (imp assumptions (imp big (imp minor (query H 34 126)))) := by
  let Γ := [minor,big,assumptions]
  have a : Seq Γ assumptions := Seq.top.weak.weak
  have b : Seq Γ big := Seq.top.weak
  have s : Seq Γ minor := Seq.top
  have lift : Seq Γ (imp (transitive 34) (imp (succAt 34 D)
      (conj (transitive D) (mem 34 D)))) :=
    (Seq.mp.liftTree (Tree.generalize 30 SuccTrans.transfer)).inst 34 (by decide)
  have d := (lift.mp a.second.first).mp s.first
  have ht := (((Seq.mp.liftTree totalH).mp a).mp s.first).mp b.second.second
  have gt := (Seq.mp.liftTree totalG).mp s.second.first
  have hr := (Seq.mp.liftTree RankBridge.rule).mp b.first
  have gr := (Seq.mp.liftTree ruleG).mp s.second.second.second
  have input : Seq Γ RankRule.hypotheses :=
    Seq.pair d.first (Seq.pair ht (Seq.pair gt (Seq.pair hr gr)))
  have same := (Seq.mp.liftTree RankRule.openProof).mp input
  have r := ((((Seq.mp.liftTree readBack).mp same).mp d.second).mp ht).mp s.second.second.first
  exact r.intro.intro.intro.proof

#check align
#print axioms align
end LTF.C.Hilbert.RankCompare
