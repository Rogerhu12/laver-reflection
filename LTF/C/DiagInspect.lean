import LTF.C.DiagTruth
import LTF.C.DiagonalSeed

/-! Compare the two bounded tests at the same transported tuple. -/
namespace LTF.C.Hilbert.C2.DiagInspect
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (maps bundle comparison)
open Coordinate (graphs inDomain)
open LimitCodes (chain flip)
open Geometry.NestedDiagonal (diag)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def stateAt (v r : Nat) := conj Three.facts (conj (transitive v)
  (conj (LimitCodes.clauses v r) (conj (DiagCodes.eqClauses v r) DiagSyntax.guards)))
def tuple (s v a b : Nat) := conj (maps s 6 v) (Coordinate.name s a b)
def below (s a : Nat) := ex 55 (conj (mem 55 a) (diag s 55))
def tested (s r a b : Nat) := conj (iff (query r 82 s) (diag a b))
  (iff (query r 106 s) (below a b))

private def compute : Rule (stateAt 3 8)
    (imp (tuple 10 3 50 51) (tested 10 8 50 51)) := by
  let Γ := [tuple 10 3 50 51,stateAt 3 8]
  have h : Seq Γ (stateAt 3 8) := Seq.top.weak
  have t : Seq Γ (tuple 10 3 50 51) := Seq.top
  have choose : Seq Γ (imp Three.facts (imp (maps 10 6 3)
      (ex 55 (query 10 23 55)))) :=
    (Seq.mp.liftTree (Tree.generalize 40 Triple.get23)).inst 10 (by decide +kernel)
  have a := (Seq.mp.liftTree DiagSyntax.read82).mp h
  have b := (Seq.mp.liftTree DiagSyntax.read106).mp h
  have d : Seq Γ (tested 10 8 50 51) := by
    apply Seq.obtainEx ((choose.mp h.first).mp t.first) _ (fresh (by decide +kernel)) (by decide)
    let Δ := query 10 23 55::Γ
    have p : Seq Δ (Triple.pack 10 50 51 55) :=
      Seq.pair t.first.weak (Seq.pair t.second.first.weak (Seq.pair t.second.second.weak Seq.top))
    have x := ((a.spec.spec.spec.inst 55 (by decide +kernel)).weak.mp p)
    have y := ((b.spec.spec.spec.inst 55 (by decide +kernel)).weak.mp p)
    have u : Seq Δ (iff (query 8 82 10) (diag 50 51)) :=
      chain x (Seq.mp.liftTree Geometry.DiagonalReading.readD)
    have v : Seq Δ (iff (query 8 106 10) (below 50 51)) :=
      chain y (Seq.mp.liftTree Geometry.DiagonalReading.readE)
    exact Seq.pair u v
  exact d.intro.intro.proof

private def source : Rule (stateAt 3 8)
    (imp (tuple 10 3 31 32) (tested 10 8 31 32)) := by
  let t := Tree.generalize 50 (Tree.generalize 51 compute)
  have d : Seq [] (imp (stateAt 3 8) (imp (tuple 10 3 31 32) (tested 10 8 31 32))) :=
    ((Seq.mp.liftTree t).inst 31 (by decide +kernel)).inst 32 (by decide +kernel)
  exact d.proof

private def target : Rule (stateAt 4 9)
    (imp (tuple 11 4 41 42) (tested 11 9 41 42)) := by
  let t := Tree.generalize 3 (Tree.generalize 8 (Tree.generalize 10
    (Tree.generalize 50 (Tree.generalize 51 compute))))
  have d : Seq [] (imp (stateAt 4 9) (imp (tuple 11 4 41 42) (tested 11 9 41 42))) :=
    (((((Seq.mp.liftTree t).inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).inst 11
      (by decide +kernel)).inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  exact d.proof

private def pairData := conj DiagSyntax.valid (conj (stateAt 3 8) (stateAt 4 9))
private def common := conj (tuple 10 3 31 32) (tuple 11 4 41 42)
private def result := Geometry.DiagonalSeed.observes 31 32 41 42

private def readTogether : Rule pairData (imp common (imp AtomicClause.agreement result)) := by
  let Γ := [AtomicClause.agreement,common,pairData]
  have h : Seq Γ pairData := Seq.top.weak.weak
  have a : Seq Γ common := Seq.top.weak
  have f : Seq Γ AtomicClause.agreement := Seq.top
  have x := ((Seq.mp.liftTree source).mp h.second.first).mp a.first
  have y := ((Seq.mp.liftTree target).mp h.second.second).mp a.second
  have m := (f.inst 82 (by decide)).mp h.first.first
  have n := (f.inst 106 (by decide)).mp h.first.second
  exact (Seq.pair (chain (flip x.first) (chain m y.first))
    (chain (flip x.second) (chain n y.second))).intro.intro.intro.proof

private def side := conj pairData (conj AtomicClause.agree MemberTest.base)
private def atSource : Rule side (imp (tuple 10 3 31 32) result) := by
  let Γ := [tuple 10 3 31 32,side]
  have h : Seq Γ side := Seq.top.weak
  have x : Seq Γ (tuple 10 3 31 32) := Seq.top
  have u := h.second.first.spec.mp x.first
  have i := h.first.second.first.first.second
  have b := h.second.second
  have m := ((Seq.mp.liftTree Coordinate.move).mp x.first.first.second).mp b.first.first.second
  have d : Seq Γ result := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide)
    have t : Seq (comparison::Γ) comparison := Seq.top
    have k := (m.weak.mp t.second.first).mp (Seq.pair i.first.weak i.second.first.weak)
    have z := ((k.mp b.second.second.weak).mp x.second.weak).mp b.second.first.weak
    exact (((Seq.mp.liftTree readTogether).mp h.first.weak).mp
      (Seq.pair x.weak (Seq.pair t.first z))).mp t.second.second
  exact d.intro.intro.proof

private def useSide : Rule side result := by
  have h : Seq [side] side := Seq.top
  have k := ((Seq.mp.liftTree LimitCodes.getTuple).mp h.first.second.first.first).mp h.second.second.second.second
  have v : Seq [side] result := Seq.obtainEx k (((Seq.mp.liftTree atSource).mp h).weak.mp Seq.top)
    (fresh (by decide +kernel)) (by decide)
  exact v.intro.proof

private def instanceData := conj bundle (conj Three.facts (conj LimitCodes.stages MemberTest.base))
private def onCodes : Rule instanceData (imp DiagSyntax.codes result) := by
  let Γ := [DiagSyntax.codes,instanceData]
  have h : Seq Γ instanceData := Seq.top.weak
  have s := (Seq.mp.liftTree LimitCodes.project).mp h.first
  have e := (Seq.mp.liftTree DiagCodes.eqForm).mp s
  have k := (((Seq.mp.liftTree DiagSyntax.formation).mp (Seq.pair s e)).mp
    h.second.first).mp (Seq.top : Seq Γ DiagSyntax.codes)
  have l := Seq.pair s.first.second.first (Seq.pair s.second.first.second.first s.second.second.second.first)
  have r := Seq.pair s.first.second.second.first
    (Seq.pair s.second.first.second.second s.second.second.second.second)
  have x := (Seq.mp.liftTree DiagCodes.eqRead).mp h.first
  have y := (Seq.mp.liftTree DiagCodes.eqReadTarget).mp h.first
  have a : Seq Γ (stateAt 3 8) := Seq.pair h.second.first
    (Seq.pair h.second.second.first.first (Seq.pair l (Seq.pair x k.first)))
  have b : Seq Γ (stateAt 4 9) := Seq.pair h.second.first
    (Seq.pair h.second.second.first.second (Seq.pair r (Seq.pair y k.first)))
  have p : Seq Γ pairData := Seq.pair k.second (Seq.pair a b)
  have f := (Seq.mp.liftTree Quantified.agree).mp h.first
  exact ((Seq.mp.liftTree useSide).mp
    (Seq.pair p (Seq.pair f h.second.second.second))).intro.intro.proof

private def onBundle : Rule instanceData result := by
  have a : Seq [DiagSyntax.codes,instanceData] result := ⟨onCodes⟩
  have p := Height.unpack DiagSyntax.names a (by decide +kernel)
  exact (p.intro.mp (Seq.mp.liftTree DiagSyntax.create)).intro.proof

private def useThree : Rule LimitCodes.assumptions (imp graphs (imp Three.facts result)) := by
  let Γ := [Three.facts,graphs,LimitCodes.assumptions]
  have h : Seq Γ LimitCodes.assumptions := Seq.top.weak.weak
  have t : Seq Γ Three.facts := Seq.top
  have a := (Seq.mp.liftTree AtomicClause.derive).mp h.first
  have b := ((Seq.mp.liftTree MemberTest.domain).mp a.first).mp (Seq.top.weak : Seq Γ graphs)
  have n : Seq Γ AtomicClause.num := Alpha.convert t.first (by decide +kernel)
  have z : Seq Γ AtomicClause.tested := h.first.second
  have g := z.spec.mp n
  have d : Seq (bundle::Γ) result := (Seq.mp.liftTree onBundle).mp
    (Seq.pair Seq.top (Seq.pair t.weak (Seq.pair h.second.weak b.weak)))
  exact ((Height.unpack [7,8,9] d (by decide +kernel)).intro.mp g).intro.intro.intro.proof

def transfer : Rule LimitCodes.assumptions
    (imp graphs (Geometry.DiagonalSeed.observes 31 32 41 42)) := by
  have w : Seq [Three.facts,graphs,LimitCodes.assumptions] result := ⟨useThree⟩
  have p := Height.unpack [20,21,23,6] w (by decide +kernel)
  exact (p.intro.mp (Seq.mp.liftTree Three.create)).intro.intro.proof

def atSeed : Rule Geometry.seed Geometry.FirstDiagonal.tests :=
  Geometry.DiagonalSeed.build transfer

#check transfer
#print axioms transfer
#check atSeed
#print axioms atSeed
end LTF.C.Hilbert.C2.DiagInspect
