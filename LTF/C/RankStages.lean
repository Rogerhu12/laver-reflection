import LTF.C.SameHierarchy
import LTF.C.RankColumns

/-! Relate the independently witnessed rank stages in the table formula
to the same top hierarchy. In particular, nesting and smallness of
these stages are consequences of the two original rank clauses. -/
namespace LTF.C.Hilbert.RankStages
open Formula LTF
open RankRule (H G D)
open EntryCanon (query)
open CommonRank (layer level chain below)
open SameHierarchy (linear here)
open RankCompare (big minor assumptions)
open IdentityDiagonal (rankData smallLimit smallStage)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def down := all 34 (imp (mem 34 27) (transitive 34))
def orderData := conj (transitive 27) (conj down linear)
def orderProof : Tree (imp rankData orderData) := by
  have h : Seq [rankData] rankData := Seq.top
  have t : Seq [rankData] (transitive 27) := Alpha.convert h.first.first.first (by decide +kernel)
  have d : Seq [rankData] down := Alpha.convert h.first.first.second.first (by decide +kernel)
  have l : Seq [rankData] linear := Alpha.convert h.first.first.second.second (by decide +kernel)
  exact (Seq.pair t (Seq.pair d l)).intro.proof

def graph := conj (InternalCut.stage 27 30) (Coordinate.total H 27)
private def graphBase : Tree (imp (conj OpenB.low OpenB.domainStage)
    (ex H (RankCut.graph H))) := by
  have a : Seq [conj OpenB.low OpenB.domainStage] RankCut.result := ⟨RankCut.derive⟩
  let p := conj (RankCut.graph H) RankCut.levels
  have r := Stage.liftEx H (Seq.top (Γ:=[]) (p:=p)).first.intro.proof
  exact ((Seq.mp.liftTree r).mp a).intro.proof

def getGraph : Tree (imp rankData (ex H graph)) := by
  have h : Seq [rankData] (conj smallLimit smallStage) := ⟨IdentityDiagonal.localRank⟩
  have u : Seq [rankData] (imp (conj smallLimit smallStage) (ex H graph)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 graphBase))).inst 27
      (by decide +kernel)).inst 30 (by decide +kernel)
  exact (u.mp h).intro.proof

def body := conj (succAt 34 51) (conj (conj Truncated.clean (Coordinate.total 53 51))
  (conj (query 53 34 126) (Endpoint.rule 53)))
def stage := ex 51 (ex 53 body)
def actual := OpenB.read (B.EmbeddingFormula.rankStage (34 : Fin 140) 126)
def decode : Tree (imp actual stage) := Alpha.sound 96 actual stage (by decide +kernel)
def encode : Tree (imp stage actual) := Alpha.sound 96 stage actual (by decide +kernel)

private def small := conj (succAt 34 51) (conj (Coordinate.total 53 51)
  (conj (query 53 34 126) (Endpoint.rule 53)))

private def read : Tree (imp assumptions (imp big (imp actual (query H 34 126)))) := by
  let Γ := [actual,big,assumptions]
  have v : Seq Γ (imp assumptions (imp big (imp small (query H 34 126)))) :=
    ((Seq.mp.liftTree (Tree.generalize D (Tree.generalize G RankCompare.align))).inst 51
      (by decide +kernel)).inst 53 (by decide +kernel)
  have t := (v.mp Seq.top.weak.weak).mp Seq.top.weak
  have h : Seq (body::Γ) body := Seq.top
  have y := t.weak.mp (Seq.pair h.first (Seq.pair h.second.first.second h.second.second))
  have u := (Height.unpack [51,53] y (by decide +kernel)).intro
  exact (u.mp ((Seq.mp.liftTree decode).mp Seq.top)).intro.intro.intro.proof

def aligned : Tree (imp orderData (imp big (imp (level 126) (ex 34 (here 34 126))))) := by
  let Γ := [level 126,big,orderData]
  have o : Seq Γ orderData := Seq.top.weak.weak
  have b : Seq Γ big := Seq.top.weak
  have h : Seq Γ (ex 34 (layer 34 126)) :=
    (Seq.mp.liftTree (Alpha.sound 3 (level 126) (ex 34 (layer 34 126)) (by decide +kernel))).mp Seq.top
  have x : Seq Γ (ex 34 (here 34 126)) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
    have a : Seq (layer 34 126::Γ) (layer 34 126) := Seq.top
    have f := Seq.pair o.first.weak (Seq.pair (o.second.first.spec.weak.mp a.first) a.first)
    have j := (((Seq.mp.liftTree read).mp f).mp b.weak).mp a.second
    exact Seq.witness 34 (Seq.pair a.first j)
  exact x.intro.intro.intro.proof

private def bounded : Tree (imp big (imp (here 34 126) (mem 126 30))) := by
  let Γ := [here 34 126,big]
  have h : Seq Γ big := Seq.top.weak
  have a : Seq Γ (here 34 126) := Seq.top
  have t : Seq Γ (imp (query H 27 30) (RankPair.rule 27 30)) :=
    (h.first.inst 27 (by decide)).inst 30 (by decide)
  have u : Seq Γ (iff (mem 126 30) (RankPair.test 27 126)) :=
    (t.mp h.second.first).inst 126 (by decide)
  have s : Seq Γ (RankRule.sub 126 126) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have z : Seq Γ (RankPair.test 27 126) := by
    let e := RankPair.earlier 27 126 34 13
    have k : Seq Γ (ex 13 e) := by
      have n : Seq (all 13 (neg e)::Γ) (all 13 (neg e)) := Seq.top
      exact Seq.deny (Seq.pair a.first (Seq.pair a.second s)).weak (n.inst 126 (by decide))
    let p := all 2 (neg (ex 13 (RankPair.earlier 27 126 2 13)))
    have n : Seq (p::Γ) p := Seq.top
    exact Seq.deny k.weak (n.inst 34 (by decide))
  exact (u.second.mp z).intro.intro.proof

private def compare : Tree (imp orderData (imp big chain)) := by
  let Γ := [level 127,level 126,big,orderData]
  have o : Seq Γ orderData := Seq.top.weak.weak.weak
  have h : Seq Γ big := Seq.top.weak.weak
  have u := ((Seq.mp.liftTree aligned).mp o).mp h
  have v : Seq Γ (imp orderData (imp big (imp (level 127) (ex 34 (here 34 127))))) :=
    (Seq.mp.liftTree (Tree.generalize 126 aligned)).inst 127 (by decide +kernel)
  have a := u.mp Seq.top.weak
  have b : Seq Γ (ex 35 (here 35 127)) :=
    Alpha.convert (((v.mp o).mp h).mp Seq.top) (by decide +kernel)
  have t := (((Seq.mp.liftTree SameHierarchy.along).mp o.first).mp o.second.second).mp h
  have x : Seq Γ (imp (mem 15 126) (imp (mem 16 127) (imp (neg (mem 16 126)) (mem 15 127)))) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide)
    exact (t.weak.weak.mp Seq.top.weak).mp Seq.top
  have j := Seq.gen 127 x.intro.intro (fresh (by decide +kernel))
  have k := Seq.gen 126 j (fresh (by decide +kernel))
  have l := Seq.gen 16 k (fresh (by decide +kernel))
  exact (Seq.gen 15 l (fresh (by decide +kernel))).intro.intro.proof

def derive : Tree (imp rankData RankColumns.ranks) := by
  have h : Seq [rankData] rankData := Seq.top
  have o := (Seq.mp.liftTree orderProof).mp h
  have w : Seq [rankData] (conj below chain) := by
    apply Seq.obtainEx ((Seq.mp.liftTree getGraph).mp h) _ (fresh (by decide +kernel)) (by decide +kernel)
    have g : Seq [graph,rankData] graph := Seq.top
    have b : Seq [graph,rankData] big := Seq.pair g.first.first (Seq.pair g.first.second.first g.second)
    have s := ((Seq.mp.liftTree aligned).mp o.weak).mp b
    have p := (Seq.mp.liftTree bounded).mp b
    have a : Seq [level 126,graph,rankData] (mem 126 30) :=
      Seq.obtainEx (s.weak.mp Seq.top) (p.weak.weak.mp Seq.top) (fresh (by decide +kernel)) (by decide)
    have t := Seq.gen 126 a.intro (fresh (by decide +kernel))
    exact Seq.pair t (((Seq.mp.liftTree compare).mp o.weak).mp b)
  exact (Seq.pair h w).intro.proof

def ticket := conj rankData (conj ColumnProof.traces (conj CommonRank.law (ex 115 RankColumns.selected)))
def recognize : Tree (imp ticket Height.recognize) := by
  have h : Seq [ticket] ticket := Seq.top
  have p := (Seq.mp.liftTree derive).mp h.first
  exact ((Seq.mp.liftTree RankColumns.recognize).mp (Seq.pair p h.second)).intro.proof

def checkedRecognition : Checked (closed (imp ticket Height.recognize)) :=
  compile (Tree.bindAll recognize)

#check derive
#print axioms derive
#check checkedRecognition
#print axioms checkedRecognition
end LTF.C.Hilbert.RankStages
