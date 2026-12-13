/- Adapted for the G14 column construction from LTF/UG3/Layers.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Square
import LTF.U1.Adjunction

/-! Construct each lower rank certificate by restricting the hierarchy
to the successor of the desired ordinal. The unbounded membership recursion
must be checked again even after agreeing on the smaller domain. -/
namespace LTF.UG2.Column.Layers
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open LTF.U1.Geometry (layer layered)
open EntryCanon (query)
open Ordered (op)
open RankRule (sub)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def makeSuccessor : Tree (ex 51 (succAt 116 51)) := by
  have h : Seq [] (all 60 (all 61 (ex 65 (Junk.add 60 61 65)))) := ⟨Junk.adjoin⟩
  have a : Seq [] (ex 51 (Junk.add 116 116 51)) :=
    Alpha.convert ((h.inst 116 (by decide)).inst 116 (by decide)) (by decide)
  let p := Junk.add 116 116 51
  have v : Seq [p] p := Seq.top
  have w : Seq [p] (conj (imp (mem 7 116) (mem 7 51))
      (imp (mem 7 51) (imp (neg (mem 7 116)) (eq 7 116)))) := v.second.inst 7 (by decide)
  have z : Seq [p] (imp (imp (neg (mem 7 116)) (eq 7 116)) (mem 7 51)) := by
    apply Seq.intro
    let Γ := [neg (mem 7 51),imp (neg (mem 7 116)) (eq 7 116),p]
    have n : Seq Γ (neg (mem 7 116)) := Seq.deny (w.first.weak.weak.weak.mp Seq.top) Seq.top.weak
    have e : Seq Γ (eq 7 116) := Seq.top.weak.mp n
    have k : Seq Γ (neg (mem 116 51)) := eqMove e (Seq.top : Seq Γ (neg (mem 7 51))) (by decide)
    exact Seq.raa v.first.weak.weak k
  have r := Seq.gen 7 (Seq.pair w.second z) (fresh (by decide))
  exact (Stage.liftEx 51 r.intro.proof).mp a.proof

private def inside : Rule (conj (transitive 27) (mem 116 27))
    (imp (succAt 116 51) (sub 51 27)) := by
  let p := conj (transitive 27) (mem 116 27)
  let Γ := [mem 16 51,succAt 116 51,p]
  have i : Seq Γ p := Seq.top.weak.weak
  have s : Seq Γ (succAt 116 51) := Seq.top.weak
  have t : Seq Γ (imp (mem 116 27) (all 2 (imp (mem 2 116) (mem 2 27)))) :=
    i.first.inst 116 (by decide)
  have u : Seq Γ (imp (mem 16 116) (mem 16 27)) := (t.mp i.second).inst 16 (by decide)
  have m : Seq Γ (iff (mem 16 51) (imp (neg (mem 16 116)) (eq 16 116))) :=
    s.inst 16 (by decide)
  have r : Seq Γ (mem 16 27) := by
    have n : Seq (neg (mem 16 27)::Γ) (neg (mem 16 116)) :=
      Seq.deny (u.weak.weak.mp Seq.top) Seq.top.weak
    have e := (m.first.mp (Seq.top : Seq Γ (mem 16 51))).weak.mp n
    have k : Seq (neg (mem 16 27)::Γ) (neg (mem 116 27)) :=
      eqMove e (Seq.top : Seq (neg (mem 16 27)::Γ) (neg (mem 16 27))) (by decide)
    exact Seq.raa i.second.weak k
  exact (Seq.gen 16 r.intro (fresh (by decide))).intro.intro.proof

private def transNext : Rule (transitive 116)
    (imp (succAt 116 51) (conj (transitive 51) (mem 116 51))) := by
  have h : Seq [] (all 30 (all RankRule.D (imp (transitive 30)
      (imp (succAt 30 RankRule.D) (conj (transitive RankRule.D) (mem 30 RankRule.D)))))) :=
    ⟨.generalize 30 (.generalize RankRule.D SuccTrans.transfer)⟩
  exact ((h.inst 116 (by decide)).inst 51 (by decide)).proof

private def clean : Rule Truncated.definition Truncated.clean := by
  have h : Seq [Truncated.definition] Truncated.definition := Seq.top
  have k : Seq [Truncated.definition]
      (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) := h.inst 36 (by decide)
  exact (Seq.gen 36 (Seq.intro (k.first.weak.mp Seq.top).second) (fresh (by decide))).intro.proof

private def inject : Rule (op 16 37 38) (imp (op 16 1 3)
    (conj (eq 37 1) (eq 38 3))) := by
  have s : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
      (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33 (.generalize 34 Ordered.inject))))⟩
  exact (((((s.inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
    1 (by decide)).inst 3 (by decide)).proof

private def typed : Rule Truncated.clean (imp (query 53 1 3) (mem 1 51)) := by
  let Γ := [query 53 1 3,Truncated.clean]
  have r : Seq Γ Truncated.clean := Seq.top.weak
  have k : Seq Γ (imp (mem 16 53) (Truncated.keep 16)) := r.inst 16 (by decide)
  have d : Seq Γ (mem 1 51) := by
    apply Seq.obtainEx (Seq.top : Seq Γ (query 53 1 3)) _ (fresh (by decide)) (by decide)
    let Δ := conj (mem 16 53) (op 16 1 3)::Γ
    have u : Seq Δ (conj (mem 16 53) (op 16 1 3)) := Seq.top
    apply Seq.obtainEx (k.weak.mp u.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Ω := Truncated.coordinate 16::ex 38 (Truncated.coordinate 16)::Δ
    have h : Seq Ω (Truncated.coordinate 16) := Seq.top
    have z := ((Seq.mp.liftTree inject).mp h.second).mp u.second.weak.weak
    exact eqMove z.first h.first (by decide)
  exact d.intro.intro.proof

private def earlier (f : Nat) := conj (mem 2 1) (conj (query f 2 13) (sub 15 13))
private def lower (f : Nat) := ex 2 (ex 13 (earlier f))
private def premise := conj (transitive 51) (conj (mem 1 51) Truncated.agrees)

private def comparePredecessors : Rule premise (iff (lower 52) (lower 53)) := by
  have h : Seq [premise] premise := Seq.top
  have t := h.first.spec.mp h.second.first
  have k : Seq [premise] (imp (mem 2 51) (all 38 (iff (query 53 2 38) (query 52 2 38)))) :=
    h.second.second.inst 2 (by decide)
  have m : Seq [mem 2 1,premise] (iff (query 53 2 13) (query 52 2 13)) :=
    (k.weak.mp (t.spec.weak.mp Seq.top)).inst 13 (by decide)
  have f : Seq [premise] (imp (lower 52) (lower 53)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [earlier 52,ex 13 (earlier 52),lower 52,premise]
    have a : Seq Γ (earlier 52) := Seq.top
    have e := m.intro.weak.weak.weak.mp a.first
    exact Seq.witness 2 (Seq.witness 13
      (Seq.pair a.first (Seq.pair (e.second.mp a.second.first) a.second.second)))
  have g : Seq [premise] (imp (lower 53) (lower 52)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [earlier 53,ex 13 (earlier 53),lower 53,premise]
    have a : Seq Γ (earlier 53) := Seq.top
    have e := m.intro.weak.weak.weak.mp a.first
    exact Seq.witness 2 (Seq.witness 13
      (Seq.pair a.first (Seq.pair (e.first.mp a.second.first) a.second.second)))
  exact (Seq.pair f g).intro.proof

private def recursively := conj (Endpoint.rule 52)
  (conj (transitive 51) (conj Truncated.clean Truncated.agrees))

private def transfer : Rule recursively (Endpoint.rule 53) := by
  let Γ := [query 53 1 3,recursively]
  have h : Seq Γ recursively := Seq.top.weak
  have z : Seq Γ (query 53 1 3) := Seq.top
  have x := ((Seq.mp.liftTree typed).mp h.second.second.first).mp z
  have a : Seq Γ (imp (mem 1 51) (all 38 (iff (query 53 1 38) (query 52 1 38)))) :=
    h.second.second.second.inst 1 (by decide)
  have b : Seq Γ (iff (query 53 1 3) (query 52 1 3)) := (a.mp x).inst 3 (by decide)
  have v : Seq Γ (iff (mem 15 3) (lower 52)) := (h.first.spec.spec.mp (b.first.mp z)).spec
  have k := (Seq.mp.liftTree comparePredecessors).mp (Seq.pair h.second.first (Seq.pair x h.second.second.second))
  have r := Seq.pair (Seq.intro (k.first.weak.mp (v.first.weak.mp Seq.top)))
    (Seq.intro (v.second.weak.mp (k.second.weak.mp Seq.top)))
  have j := Seq.gen 15 r (fresh (by decide))
  exact (Seq.gen 1 (Seq.gen 3 j.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def unique (f : Nat) := conj (query f 36 37) (all 38 (imp (query f 36 38) (eq 37 38)))
private def subgraph := conj (Coordinate.total 52 27) (conj (sub 51 27) Truncated.agrees)

private def total : Rule subgraph (Coordinate.total 53 51) := by
  let Γ := [mem 36 51,subgraph]
  have h : Seq Γ subgraph := Seq.top.weak
  have i : Seq Γ (mem 36 51) := Seq.top
  have k : Seq Γ (imp (mem 36 51) (mem 36 27)) := h.second.first.inst 36 (by decide)
  have a : Seq Γ (imp (mem 36 51) (all 38 (iff (query 53 36 38) (query 52 36 38)))) :=
    h.second.second.inst 36 (by decide)
  have b : Seq Γ (iff (query 53 36 37) (query 52 36 37)) := (a.mp i).inst 37 (by decide)
  have d : Seq Γ (ex 37 (unique 53)) := by
    apply Seq.obtainEx (h.first.spec.mp (k.mp i)) _ (fresh (by decide)) (by decide)
    have u : Seq (unique 52::Γ) (unique 52) := Seq.top
    have v := Seq.intro (u.second.spec.weak.mp ((a.mp i).spec.first.weak.weak.mp Seq.top))
    exact Seq.witness 37 (Seq.pair (b.second.weak.mp u.first) (Seq.gen 38 v (fresh (by decide))))
  exact (Seq.gen 36 d.intro (fresh (by decide))).intro.proof

private def source (f : Nat) := conj (Endpoint.rule f) (Coordinate.total f 27)
private def parameters := conj (transitive 27) (conj (mem 116 27) (transitive 116))
private def bundle := conj parameters (source 52)
private def scope := [Truncated.definition,succAt 116 51,bundle]

private def entry : Rule (conj (Coordinate.total 53 51) (mem 116 51))
    (ex 117 (query 53 116 117)) := by
  let p := conj (Coordinate.total 53 51) (mem 116 51)
  have h : Seq [p] p := Seq.top
  have k : Seq [p] (imp (mem 116 51) (ex 37 (conj (query 53 116 37)
      (all 38 (imp (query 53 116 38) (eq 37 38)))))) := h.first.inst 116 (by decide)
  have d := (Seq.mp.liftTree (Stage.liftEx 37 (project (p := query 53 116 37)
    (q := all 38 (imp (query 53 116 38) (eq 37 38)))))).mp (k.mp h.second)
  have u : Seq [p] (ex 117 (query 53 116 117)) := Alpha.convert d (by decide)
  exact u.intro.proof

private def complete := conj (succAt 116 51) (conj (conj Truncated.clean (Coordinate.total 53 51))
  (conj (query 53 116 117) (Endpoint.rule 53)))

private def assemble : Seq scope (ex 117 (ex 51 (ex 53 complete))) := by
  have h : Seq scope bundle := Seq.top.weak.weak
  have s : Seq scope (succAt 116 51) := Seq.top.weak
  have c : Seq scope Truncated.definition := Seq.top
  have a := (Seq.mp.liftTree Truncated.lookup).mp c
  have b := (Seq.mp.liftTree clean).mp c
  have i := ((Seq.mp.liftTree inside).mp (Seq.pair h.first.first h.first.second.first)).mp s
  have t := ((Seq.mp.liftTree transNext).mp h.first.second.second).mp s
  have f := (Seq.mp.liftTree total).mp (Seq.pair h.second.second (Seq.pair i a))
  have d := (Seq.mp.liftTree transfer).mp (Seq.pair h.second.first (Seq.pair t.first (Seq.pair b a)))
  apply Seq.obtainEx ((Seq.mp.liftTree entry).mp (Seq.pair f t.second)) _ (fresh (by decide)) (by decide)
  exact Seq.witness 117 (Seq.witness 51 (Seq.witness 53
    (Seq.pair s.weak (Seq.pair (Seq.pair b.weak f.weak) (Seq.pair Seq.top d.weak)))))

private def actual := OpenB.read (LTF.B.EmbeddingFormula.rankStage (116 : Fin 140) 117)

private def rank : Rule (ex 51 (ex 53 complete)) actual :=
  Alpha.sound 96 (ex 51 (ex 53 complete)) actual (by decide)

private def produce : Rule bundle (ex 117 (layer 116 117)) := by
  have h : Seq [bundle] bundle := Seq.top
  have v : Seq [bundle] (ex 117 (ex 51 (ex 53 complete))) := by
    apply Seq.obtainEx (Seq.mp.liftTree makeSuccessor) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx (Seq.mp.liftTree Truncated.separate) assemble (fresh (by decide)) (by decide)
  have d : Seq [bundle] (ex 117 (layer 116 117)) := by
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    exact Seq.witness 117 (Seq.pair h.first.second.first.weak ((Seq.mp.liftTree rank).mp Seq.top))
  exact d.intro.proof

private def firstData := conj OpenB.low OpenB.domainStage
private def origin := conj (Endpoint.rule 20) (Coordinate.total 20 1)
private def baseGraph : Rule firstData (ex 20 origin) := by
  have w : Seq [firstData] RankCut.result := (Seq.mp.liftTree RankCut.derive).mp Seq.top
  have d : Seq [firstData] (ex 20 origin) := by
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    let p := conj (RankCut.graph 20) RankCut.levels
    have u : Seq [p,firstData] p := Seq.top
    exact Seq.witness 20 (Seq.pair u.first.first.first u.first.second)
  exact d.intro.proof

private def graph : Rule Square.rankData (ex 52 (source 52)) := by
  have t : Seq [] (all 1 (all 3 (imp firstData (ex 20 origin)))) :=
    ⟨.generalize 1 (.generalize 3 baseGraph)⟩
  have s : Seq [] (imp Square.rankData (ex 20 (source 20))) :=
    (t.inst 27 (by decide)).inst Height.D (by decide)
  have k : Rule (ex 20 (source 20)) (ex 52 (source 52)) := Alpha.sound 64 (ex 20 (source 20)) (ex 52 (source 52)) (by decide)
  exact cut s.proof k

private def ordinal : Rule Square.rankData
    (conj (transitive 27) (all 116 (imp (mem 116 27) (transitive 116)))) := by
  have h : Seq [Square.rankData] Square.rankData := Seq.top
  have p : Seq [Square.rankData] (transitive 27) := Alpha.convert h.first.first.first (by decide)
  have q : Seq [Square.rankData] (all 116 (imp (mem 116 27) (transitive 116))) :=
    Alpha.convert h.first.first.second.first (by decide)
  exact (Seq.pair p q).intro.proof

def each : Rule Square.rankData
    (all 116 (imp (mem 116 27) (ex 117 (layer 116 117)))) := by
  let Γ := [mem 116 27,Square.rankData]
  have h : Seq Γ Square.rankData := Seq.top.weak
  have i : Seq Γ (mem 116 27) := Seq.top
  have a := (Seq.mp.liftTree ordinal).mp h
  have v : Seq Γ parameters := Seq.pair a.first (Seq.pair i (a.second.spec.mp i))
  have d : Seq Γ (ex 117 (layer 116 117)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree graph).mp h) _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree produce).mp (Seq.pair v.weak Seq.top)
  exact (Seq.gen 116 d.intro (fresh (by decide))).intro.proof

/-- The layer is a genuine rankStage with its own exact graph domain. -/
def existsLayer : Rule layered (all 116 (imp (mem 116 27) (ex 117 (layer 116 117)))) :=
  cut Square.fromLayered each

end LTF.UG2.Column.Layers
