import LTF.C.ExtensionGraph
import LTF.C.FastAlpha

/-! Put the extension into the pool with height eta.  The witness for
its restriction is the given map itself, at the same target V_eta. -/
namespace LTF.C.Hilbert.C2.Geometry.Admission
open Formula LTF
open Descent (edge)
open Height (D pool)
open ExtensionGraph (output ranged endpoint)
open LowerStage (dataAt)
open OpenB (read)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def existsAt {Γ : List Formula} {i : Nat} {p : Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def elem := read (B.EmbeddingFormula.elementary (115 : Fin 120) 30 91)
def mapCase := conj elem (escapes 115)
def permission := conj (dataAt 90 91) mapCase
def admitted (j : Nat) := ex 114 (conj (mem 114 pool) (agrees 114 j))

private def edgeRange : Rule elem (ranged 115) := by
  have h : Seq [elem] elem := Seq.top
  have f : Seq [elem] (all 110 (all 111 (imp (EntryCanon.query 115 110 111) (mem 111 91)))) :=
    Alpha.convert h.first.second (by decide +kernel)
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have d : Seq [elem] (iff (EntryCanon.query 115 110 111) (edge 115 110 111)) :=
    (((Seq.mp.liftTree g).inst 115 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have u := Seq.gen 111 (Seq.intro (f.spec.spec.weak.mp (d.second.weak.mp Seq.top))) (fresh (by decide +kernel))
  exact (Seq.gen 110 u (fresh (by decide +kernel))).intro.proof

private def aboveTest := imp (neg (mem 90 90)) (eq 90 90)
private def candidate := conj (conj aboveTest
  (conj (read (B.EmbeddingFormula.limit (90 : Fin 100)))
    (conj (LowerStage.stageAt 90 91) mapCase))) (conj (agrees 114 115) (endpoint 114))
private def body := conj (valid 108 106) (conj (agrees 114 108)
  (conj (edge 114 27 106) (all 109 (imp (edge 114 27 109) (eq 109 106)))))
private def p107 := (ex 108 body).change 106 90
private def p108 := (body.change 106 90).change 107 91
private def instanceAt := p108.change 108 115
private theorem admissionNames : FastAlpha.agrees 256 candidate instanceAt := by decide +kernel
private theorem a106 : (ex 107 (ex 108 body)).allowed 106 90 = true := by decide +kernel
private theorem a107 : p107.allowed 107 91 = true := by decide +kernel
private theorem a108 : p108.allowed 108 115 = true := by decide +kernel

private def enter : Rule candidate (eligible 114) := by
  have h : Seq [candidate] instanceAt := ⟨FastAlpha.convert 256 candidate instanceAt admissionNames⟩
  have v := existsAt (p:=p108) (i:=108) 115 h a108
  have y := existsAt (p:=p107) (i:=107) 91 v a107
  exact (existsAt (p:=ex 107 (ex 108 body)) (i:=106) 90 y a106).intro.proof

private def put : Rule poolLaw (imp permission (imp (output 114 115) (mem 114 pool))) := by
  let Γ := [output 114 115,permission,poolLaw]
  have h : Seq Γ permission := Seq.top.weak
  have l : Seq Γ poolLaw := Seq.top.weak.weak
  have u : Seq Γ (output 114 115) := Seq.top
  have t : Seq Γ aboveTest := Seq.intro (Seq.ax (.refl 90))
  have p : Seq Γ candidate :=
    Seq.pair (Seq.pair t (Seq.pair h.first.first (Seq.pair h.first.second h.second))) u.second
  have a : Seq Γ (iff (mem 114 pool) (conj (mem 114 84) (eligible 114))) :=
    l.inst 114 (by decide +kernel)
  exact (a.second.mp (Seq.pair u.first ((Seq.mp.liftTree enter).mp p))).intro.intro.intro.proof

def basis := conj poolLaw (conj ExtensionGraph.fixed (dataAt 90 91))
def fromCarrier : Rule carrierData basis := by
  have c : Seq [carrierData] carrierData := Seq.top
  have a := (Seq.mp.liftTree rank).mp c
  have l : Seq [carrierData] layered := c.first.first.first.first
  have u := (Seq.mp.liftTree Extension.facts).mp l
  have n := (Seq.mp.liftTree RankOutside.outside).mp a
  have v := Seq.pair l.second.first.second.second l.second.second.second.first
  exact (Seq.pair c.first.second (Seq.pair (Seq.pair u n) v)).intro.proof

def extend : Rule basis (imp mapCase (admitted 115)) := by
  let Γ := [mapCase,basis]
  have b : Seq Γ basis := Seq.top.weak
  have m : Seq Γ mapCase := Seq.top
  have r := (Seq.mp.liftTree edgeRange).mp m.first
  have h := ((Seq.mp.liftTree ExtensionGraph.build).mp b.second.first).mp r
  have v := ((Seq.mp.liftTree put).mp b.first).mp (Seq.pair b.second.second m)
  have d : Seq Γ (admitted 115) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
    have t : Seq (output 114 115::Γ) (output 114 115) := Seq.top
    exact Seq.witness 114 (Seq.pair (v.weak.mp t) t.second.first)
  exact d.intro.intro.proof

#print axioms extend
end LTF.C.Hilbert.C2.Geometry.Admission
