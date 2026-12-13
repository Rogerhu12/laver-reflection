import LTF.C.RankStages
import LTF.C.IndexCut

/-! Produce a single lower rank containing any two arguments. The
lower rank is certified by an actual graph on the successor domain,
restricted by separation from the very same top hierarchy. -/
namespace LTF.C.Hilbert.RankSquare
open Formula LTF
open EntryCanon (query)
open Height (D gamma inSquare)
open IdentityDiagonal (rankData)
open RankStages (graph getGraph body stage)
open RankRule (H)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def prev (g : Nat) := conj (mem 2 1) (conj (query g 2 13) (RankRule.sub 15 13))
private def rhs (g : Nat) := ex 2 (ex 13 (prev g))

private def previous : Tree (imp (transitive 51) (imp Truncated.agrees
    (imp (mem 1 51) (iff (rhs 52) (rhs 53))))) := by
  let Γ := [mem 1 51,Truncated.agrees,transitive 51]
  have t : Seq Γ (transitive 51) := Seq.top.weak.weak
  have a : Seq Γ Truncated.agrees := Seq.top.weak
  have l := (t.spec.mp Seq.top).spec
  have c : Seq Γ (imp (mem 2 51) (all 38 (iff (query 53 2 38) (query 52 2 38)))) :=
    a.inst 2 (by decide)
  have e : Seq Γ (imp (mem 2 1) (iff (query 53 2 13) (query 52 2 13))) :=
    Seq.intro ((c.weak.mp (l.weak.mp Seq.top)).inst 13 (by decide))
  have x : Seq (prev 52::Γ) (prev 52) := Seq.top
  have y : Seq (prev 53::Γ) (prev 53) := Seq.top
  have u : Seq (prev 52::Γ) (rhs 53) := Seq.witness 2 (Seq.witness 13
    (Seq.pair x.first (Seq.pair ((e.weak.mp x.first).second.mp x.second.first) x.second.second)))
  have v : Seq (prev 53::Γ) (rhs 52) := Seq.witness 2 (Seq.witness 13
    (Seq.pair y.first (Seq.pair ((e.weak.mp y.first).first.mp y.second.first) y.second.second)))
  have b := Seq.pair (Height.unpack [2,13] u (by decide)).intro
    (Height.unpack [2,13] v (by decide)).intro
  exact b.intro.intro.intro.proof

private def restrictedRule : Tree (imp (transitive 51) (imp Truncated.definition
    (imp (Endpoint.rule 52) (Endpoint.rule 53)))) := by
  let Γ := [query 53 1 3,Endpoint.rule 52,Truncated.definition,transitive 51]
  have r : Seq Γ (Endpoint.rule 52) := Seq.top.weak
  have d : Seq Γ Truncated.definition := Seq.top.weak.weak
  have t : Seq Γ (transitive 51) := Seq.top.weak.weak.weak
  let b := Tree.generalize 24 (Tree.generalize 26 IndexCut.inside)
  have k : Seq Γ (imp Truncated.definition (imp (query 53 1 3) (mem 1 51))) :=
    ((Seq.mp.liftTree b).inst 1 (by decide)).inst 3 (by decide)
  have m := (k.mp d).mp Seq.top
  have u := (Seq.mp.liftTree Truncated.lookup).mp d
  have z : Seq Γ (imp (mem 1 51) (all 38 (iff (query 53 1 38) (query 52 1 38)))) :=
    u.inst 1 (by decide)
  have j : Seq Γ (iff (query 53 1 3) (query 52 1 3)) := (z.mp m).inst 3 (by decide)
  have w := (r.spec.spec.mp (j.first.mp Seq.top)).spec
  have v := (((Seq.mp.liftTree previous).mp t).mp u).mp m
  have f := Seq.pair (Seq.intro (v.first.weak.mp (w.first.weak.mp Seq.top)))
    (Seq.intro (w.second.weak.mp (v.second.weak.mp Seq.top)))
  have p := Seq.gen 15 f (fresh (by decide))
  have q := Seq.gen 3 p.intro (fresh (by decide))
  exact (Seq.gen 1 q (fresh (by decide))).intro.intro.intro.proof

private def indexData := RankCompare.assumptions
private def plus (i : Nat) := imp (neg (mem i 34)) (eq i 34)
private def cutDef := all 0 (iff (mem 0 51) (conj (mem 0 27) (plus 0)))
private def domainData := conj (succAt 34 51) (all 36 (imp (mem 36 51) (mem 36 27)))

private def separateIndex : Tree (ex 51 cutDef) := by
  let p := plus 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have k : Seq [] (ex 51 cutDef) := Alpha.convert (h.inst 27 (by decide)) (by decide)
  exact k.proof

private def successor : Tree (imp indexData (ex 51 domainData)) := by
  let Γ := [cutDef,indexData]
  have a : Seq Γ indexData := Seq.top.weak
  have d : Seq Γ cutDef := Seq.top
  have k : Seq Γ (iff (mem 7 51) (conj (mem 7 27) (plus 7))) := d.inst 7 (by decide)
  have t : Seq Γ (imp (mem 34 27) (all 2 (imp (mem 2 34) (mem 2 27)))) :=
    a.first.inst 34 (by decide)
  have l : Seq Γ (imp (mem 7 34) (mem 7 27)) := (t.mp a.second.second).inst 7 (by decide)
  have f : Seq Γ (imp (plus 7) (mem 7 51)) := by
    have b : Seq (plus 7::Γ) (plus 7) := Seq.top
    let Δ := neg (mem 7 27)::plus 7::Γ
    have n : Seq Δ (neg (mem 7 27)) := Seq.top
    have z : Seq Δ (neg (mem 7 34)) := Seq.deny (l.weak.weak.weak.mp Seq.top) n.weak
    have e : Seq Δ (neg (mem 34 27)) := eqMove (b.weak.mp z) n (by decide)
    have j := Seq.raa a.second.second.weak.weak e
    exact Seq.intro (k.second.weak.mp (Seq.pair j b))
  have s := Seq.gen 7 (Seq.pair (Seq.intro (k.first.weak.mp Seq.top).second) f)
    (fresh (by decide))
  have c : Seq Γ (iff (mem 36 51) (conj (mem 36 27) (plus 36))) := d.inst 36 (by decide)
  have r := Seq.gen 36 (Seq.intro (c.first.weak.mp Seq.top).first) (fresh (by decide))
  have u : Seq [indexData] (ex 51 domainData) := Seq.obtainEx (Seq.mp.liftTree separateIndex)
    (Seq.witness 51 (Seq.pair s r)) (fresh (by decide)) (by decide)
  exact u.intro.proof

private def point (g : Nat) := conj (Endpoint.rule g)
  (conj (Coordinate.total g 27) (query g 34 126))
private def stageCtx := [Truncated.definition,domainData,point 52,indexData]

private def buildStage : Seq stageCtx stage := by
  have a : Seq stageCtx indexData := Seq.top.weak.weak.weak
  have t : Seq stageCtx (point 52) := Seq.top.weak.weak
  have s : Seq stageCtx domainData := Seq.top.weak
  have d : Seq stageCtx Truncated.definition := Seq.top
  let j := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)
  have y : Seq stageCtx (imp (transitive 34) (imp (succAt 34 51)
      (conj (transitive 51) (mem 34 51)))) :=
    ((Seq.mp.liftTree j).inst 34 (by decide)).inst 51 (by decide)
  have i := (y.mp a.second.first).mp s.first
  have r := (((Seq.mp.liftTree restrictedRule).mp i.first).mp d).mp t.first
  have b := (Seq.mp.liftTree Truncated.lookup).mp d
  have u : Seq stageCtx (imp (mem 34 51) (all 38 (iff (query 53 34 38) (query 52 34 38)))) :=
    b.inst 34 (by decide)
  have e : Seq stageCtx (iff (query 53 34 126) (query 52 34 126)) :=
    (u.mp i.second).inst 126 (by decide)
  have g : Seq stageCtx (Coordinate.total 52 51) := Seq.gen 36
    (Seq.intro (t.second.first.spec.weak.mp (s.second.spec.weak.mp Seq.top))) (fresh (by decide))
  have f := ((Seq.mp.liftTree TruncatedMap.preserves).mp b).mp g
  have v : Seq stageCtx (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) :=
    d.inst 36 (by decide)
  have c : Seq stageCtx Truncated.clean := Seq.gen 36
    (Seq.intro (v.first.weak.mp Seq.top).second) (fresh (by decide))
  exact Seq.witness 51 (Seq.witness 53 (Seq.pair s.first (Seq.pair (Seq.pair c f)
    (Seq.pair (e.second.mp t.second.second) r))))

private def restrictGraph : Tree (imp indexData (imp (point 52) stage)) := by
  have a : Seq [point 52,indexData] indexData := Seq.top.weak
  have k : Seq [point 52,indexData] stage := by
    apply Seq.obtainEx ((Seq.mp.liftTree successor).mp a) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx (Seq.mp.liftTree Truncated.separate) buildStage
      (fresh (by decide)) (by decide)
  exact k.intro.intro.proof

private def certify : Tree (imp indexData (imp (point H) (CommonRank.level 126))) := by
  let Γ := [point H,indexData]
  have a : Seq Γ indexData := Seq.top.weak
  have u : Seq Γ (imp indexData (imp (point H) stage)) :=
    (Seq.mp.liftTree (Tree.generalize 52 restrictGraph)).inst H (by decide +kernel)
  have r := (Seq.mp.liftTree RankStages.encode).mp ((u.mp a).mp Seq.top)
  have w : Seq Γ (CommonRank.layer 34 126) := Seq.pair a.second.second r
  let p := all 128 (neg (CommonRank.layer 128 126))
  have n : Seq (p::Γ) p := Seq.top
  have k : Seq (p::Γ) (neg (CommonRank.layer 34 126)) := n.inst 34 (by decide +kernel)
  exact (Seq.deny w.weak k).intro.intro.proof

private def witness (i x y : Nat) := conj (mem 34 i)
  (conj (query H 34 126) (conj (mem x 126) (mem y 126)))
private def found (i x y : Nat) := ex 34 (ex 126 (witness i x y))
private def pairData := conj RankPair.doubleton (mem 38 31)
private def early := RankPair.earlier 30 38 34 126
private def pairCtx := [pairData,RankPair.both,LimitPair.input]

private def readPair : Seq pairCtx (found 30 32 33) := by
  have h : Seq pairCtx LimitPair.input := Seq.top.weak.weak
  have p : Seq pairCtx pairData := Seq.top
  have r : Seq pairCtx (imp (query H 30 31) (RankPair.rule 30 31)) :=
    (h.first.inst 30 (by decide)).inst 31 (by decide)
  have g : Seq pairCtx (iff (mem 38 31) (RankPair.test 30 38)) :=
    (r.mp h.second.first).inst 38 (by decide)
  have z : Seq pairCtx (ex 34 (ex 126 early)) := Alpha.convert (g.first.mp p.second) (by decide)
  have l : Seq pairCtx (iff (mem 32 38) (imp (neg (eq 32 32)) (eq 32 33))) :=
    p.first.inst 32 (by decide)
  have m : Seq pairCtx (iff (mem 33 38) (imp (neg (eq 33 32)) (eq 33 33))) :=
    p.first.inst 33 (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 32)) Seq.top))
  have y := m.second.mp (Seq.intro (Seq.ax (.refl 33)))
  let Δ := early::pairCtx
  have b : Seq Δ early := Seq.top
  have u : Seq Δ (imp (mem 32 38) (mem 32 126)) := b.second.second.inst 32 (by decide)
  have v : Seq Δ (imp (mem 33 38) (mem 33 126)) := b.second.second.inst 33 (by decide)
  have w : Seq Δ (found 30 32 33) := Seq.witness 34 (Seq.witness 126
    (Seq.pair b.first (Seq.pair b.second.first (Seq.pair (u.mp x.weak) (v.mp y.weak)))))
  exact (Height.unpack [34,126] w (by decide)).intro.mp z

private def fromLimit : Tree (imp LimitPair.input (imp RankPair.both (found 30 32 33))) := by
  have h : Seq [RankPair.both,LimitPair.input] LimitPair.input := Seq.top.weak
  have b := (Seq.mp.liftTree LimitPair.fromLimit).mp h
  have d := Seq.obtainEx (b.spec.spec.mp Seq.top) readPair (fresh (by decide)) (by decide)
  exact d.intro.intro.proof

private def atGamma := conj (Endpoint.rule H) (conj (query H gamma D)
  (conj (all 36 (imp (mem 36 gamma) (ex 37 (query H 36 37))))
    (LimitPair.limit.change 30 gamma)))
private def getPair : Tree (imp atGamma (imp (inSquare D) (found gamma 15 16))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32 (Tree.generalize 33 fromLimit)))
  have r : Seq [] (imp atGamma (imp (inSquare D) (found gamma 15 16))) :=
    ((((Seq.mp.liftTree u).inst gamma (by decide +kernel)).inst D (by decide +kernel)).inst
      15 (by decide +kernel)).inst 16 (by decide +kernel)
  exact r.proof

def square := ex 126 (conj (CommonRank.level 126) (inSquare 126))
private def atGraph : Tree (imp rankData (imp graph (imp (inSquare D) square))) := by
  let Γ := [inSquare D,graph,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have g : Seq Γ graph := Seq.top.weak
  have d : Seq Γ (LimitPair.down.change 30 gamma) :=
    Alpha.convert h.first.first.second.first (by decide +kernel)
  have l : Seq Γ (LimitPair.linear.change 30 gamma) :=
    Alpha.convert h.first.first.second.second (by decide +kernel)
  have s : Seq Γ (LimitPair.step.change 30 gamma) :=
    Alpha.convert h.first.second.second (by decide +kernel)
  have p : Seq Γ atGamma := Seq.pair g.first.first (Seq.pair g.first.second.first
    (Seq.pair g.first.second.second (Seq.pair d (Seq.pair l s))))
  have w := ((Seq.mp.liftTree getPair).mp p).mp Seq.top
  have o := (Seq.mp.liftTree RankStages.orderProof).mp h
  let Δ := witness gamma 15 16::Γ
  have i : Seq Δ (witness gamma 15 16) := Seq.top
  have k : Seq Δ indexData := Seq.pair o.first.weak (Seq.pair (o.second.first.spec.weak.mp i.first) i.first)
  have f : Seq Δ (point H) := Seq.pair g.first.first.weak (Seq.pair g.second.weak i.second.first)
  have q : Seq Δ square := Seq.witness 126 (Seq.pair
    (((Seq.mp.liftTree certify).mp k).mp f) i.second.second)
  have y := (Height.unpack [34,126] q (by decide +kernel)).intro.mp w
  exact y.intro.intro.intro.proof

def common : Tree (imp rankData (imp (inSquare D) square)) := by
  have h : Seq [inSquare D,rankData] rankData := Seq.top.weak
  have r := (Seq.mp.liftTree atGraph).mp h
  have d : Seq [inSquare D,rankData] square := Seq.obtainEx ((Seq.mp.liftTree getGraph).mp h)
    ((r.weak.mp Seq.top).mp Seq.top.weak) (fresh (by decide +kernel)) (by decide +kernel)
  exact d.intro.intro.proof

#check common
#print axioms common
end LTF.C.Hilbert.RankSquare
