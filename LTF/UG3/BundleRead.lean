import LTF.UG3.BundleSpace
import LTF.UG3.TableAbsolute

/-! The very same arity and language witnesses are used for the two
satisfaction tables and for agreement. Their bounds are derived
before restricting the quantifiers. -/
namespace LTF.UG3.Bundled
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (lang sat₀ sat₁ maps raw bundle)
open CodeClosure (fresh natAt)
open Inward (sameIn RankInputs)
open TableTest (atR pair three SameAt)
open Relativize (rel)
set_option maxRecDepth 16384

variable {Γ : List Formula}

def syntaxRead (u : RankInputs) (h : Seq Γ base) (k : Seq Γ (atR 6)) (f : Seq Γ (atR 7)) :
    SameAt Γ lang :=
  (Seq.mp.liftTree (Syntax.test u)).mp
    (Seq.pair h.first (Seq.pair h.second.first (Seq.pair k f)))

def firstRead (u : RankInputs) (h : Seq Γ base) (v : Seq Γ (atR 3))
    (k : Seq Γ (atR 6)) (f : Seq Γ (atR 7)) (s : Seq Γ (atR 8)) : SameAt Γ sat₀ :=
  ((((Seq.mp.liftTree (TableTest.sat u)).mp h.first).mp h.second.first).mp
    (Seq.pair k (Seq.pair v f))).mp s

def secondRead (u : RankInputs) (h : Seq Γ base) (v : Seq Γ (atR 4))
    (k : Seq Γ (atR 6)) (f : Seq Γ (atR 7)) (s : Seq Γ (atR 9)) : SameAt Γ sat₁ :=
  ((((Seq.mp.liftTree (TableTest.sat' u)).mp h.first).mp h.second.first).mp
    (Seq.pair k (Seq.pair v f))).mp s

def readTruth (u : RankInputs) : Rule here (sameIn 200 truth) := by
  let Δ := atR 8::atR 7::source
  have h : Seq Δ here := Seq.top.weak.weak.weak.weak
  have k : Seq Δ (atR 6) := Seq.top.weak.weak.weak
  have f : Seq Δ (atR 7) := Seq.top.weak
  have a := syntaxRead u h.first k f
  have b := firstRead u h.first h.second k f Seq.top
  have c : SameAt source witness :=
    TableTest.exTwo (TableTest.both a b) srcBound (fresh (by decide +kernel)) (fresh (by decide +kernel))
  have d : Seq [here] base := (Seq.top : Seq [here] here).first
  have n : Seq [here] (imp (natAt 6) (atR 6)) := d.second.first.second.inst 6 (by decide)
  exact (Relativize.underAll d.second.second.first.second.spec.weak c n
    (fresh (by decide +kernel))).intro.proof

private def readThree (u : RankInputs) :
    SameAt (atR 9::atR 8::atR 7::target) bundle := by
  let Δ := atR 9::atR 8::atR 7::target
  have h : Seq Δ data := Seq.top.weak.weak.weak.weak.weak
  have k : Seq Δ (atR 6) := Seq.top.weak.weak.weak.weak
  have f : Seq Δ (atR 7) := Seq.top.weak.weak
  have x : Seq Δ (atR 8) := Seq.top.weak
  have a := syntaxRead u h.first k f
  have b := firstRead u h.first h.second.first k f x
  have c := secondRead u h.first h.second.second.first k f Seq.top
  have o : Seq Δ Synchrony.objects :=
    Seq.pair (Seq.pair h.second.first h.second.second.first)
      (Seq.pair h.second.second.second (Seq.pair k (Seq.pair f (Seq.pair x Seq.top))))
  have d := ((Seq.mp.liftTree (Synchrony.test u)).mp h.first.first).mp o
  exact TableTest.both a (TableTest.both b (TableTest.both c d))

private def readFull (u : RankInputs) : SameAt target full := by
  have t := TableTest.exTwo (readThree u) tablesBound
    (fresh (by decide +kernel)) (fresh (by decide +kernel))
  have f : Fresh 7 target := fresh (by decide +kernel)
  exact Relativize.existential t (Relativize.findsWhen _ codesBound f) f

def readElement (u : RankInputs) : Rule data (sameIn 200 element) := by
  have d : Seq [data] base := (Seq.top : Seq [data] data).first
  have n : Seq [data] (imp (natAt 6) (atR 6)) := d.second.first.second.inst 6 (by decide)
  have m : SameAt [data] (maps 5 3 4) := (Seq.mp.liftTree (mapsRead u)).mp Seq.top
  have s : SameAt [data] accurate := Relativize.underAll d.second.second.first.second.spec.weak
    (readFull u) n (fresh (by decide +kernel))
  exact (TableTest.both m s).intro.proof

end LTF.UG3.Bundled
