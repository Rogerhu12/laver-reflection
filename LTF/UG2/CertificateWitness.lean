import LTF.UG2.CertificateTransfer

/-! Reopen the two witnesses obtained by reflecting the single
existential formula. Both membership proofs are retained explicitly. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D small)
open Relativize (rel)
open Relation (fresh)

set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

variable {Γ : List Formula} {a p q : Formula} {i : Nat}

def witnessRel (i : Nat) (m : Seq Γ a) (d : Seq Γ p) :
    Seq Γ (neg (all i (imp a (neg p)))) :=
  Seq.deny d.weak (Seq.top.spec.mp m.weak)

def obtainRel (h : Seq Γ (neg (all i (imp a (neg p)))))
    (k : Seq (conj a p::Γ) q) (fr : Fresh i Γ) (fv : q.occurs i = false) : Seq Γ q := by
  have n : Seq (neg q::Γ) (neg (conj a p)) :=
    Seq.deny (k.intro.weak.weak.mp Seq.top) Seq.top.weak
  have t : Seq (p::a::neg q::Γ) (conj a p) := Seq.pair Seq.top.weak Seq.top
  have u : Seq (a::neg q::Γ) (neg p) := Seq.deny t n.weak.weak
  exact Seq.raa (Seq.gen i u.intro (fr.cons fv)) h.weak

def inside (u : Nat) := conj (mem small u) (conj (mem 119 u) (rel u low))
def witnesses (u : Nat) := ex small (ex 119 (inside u))

def provide : Rule (inside 91) (rel 91 hasSmall) := by
  have t : Seq [inside 91] (inside 91) := Seq.top
  exact (witnessRel small t.first (witnessRel 119 t.second.first t.second.second)).intro.proof

def recover : Rule (rel D hasSmall) (witnesses D) := by
  let one := conj (mem small D) (rel D (ex 119 low))
  let two := conj (mem 119 D) (rel D low)
  have h : Seq [rel D hasSmall] (rel D hasSmall) := Seq.top
  have m : Seq [one,rel D hasSmall] one := Seq.top
  have t : Seq [two,one,rel D hasSmall] two := Seq.top
  have w : Seq [two,one,rel D hasSmall] (witnesses D) :=
    Seq.witness small (Seq.witness 119 (Seq.pair m.first.weak t))
  have v := obtainRel (i := 119) m.second w (fresh (by decide +kernel)) (by decide +kernel)
  exact (obtainRel (i := small) h v (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

def reflectWitness : Rule frame (imp inputs (imp (inside 91) (witnesses D))) := by
  have h : Seq [inside 91,inputs,frame] frame := Seq.top.weak.weak
  have v := ((Seq.mp.liftTree reflects).mp h).mp Seq.top.weak
  have u := v.mp ((Seq.mp.liftTree provide).mp Seq.top)
  exact ((Seq.mp.liftTree recover).mp u).intro.intro.intro.proof

end LTF.UG2.Small
