import LTF.U1.Geometry
import LTF.U1.Adjunction

/-! Two graph separations for G38.  A row is the actual subset of
a fixed envelope.  Thus extensionality compares rows even on non-pairs. -/

namespace LTF.UG4.Cuts
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Ordered (op)
open Stage (g elt)
open Height (D segments)
open LTF.U1.Junk (clearSlots)
set_option maxRecDepth 4096

def inside (x : Nat) (v : Fin 140) (s : Nat) := pieceAt x v s
def inner (x t : Nat) := ex 102 (ex 103 (conj (op t 102 103) (inside x 102 103)))
def row (x r : Nat) := all 0 (iff (mem 0 r) (conj (mem 0 70) (inner x 0)))
def outside (x r : Nat) := conj (elt x) (row x r)
def outer (t : Nat) := ex 104 (ex 105 (conj (op t 104 105) (outside 104 105)))
def table := all 0 (iff (mem 0 Diagonal.cuts) (conj (mem 0 71) (outer 0)))

def innerBound := all 112 (all 113 (imp (inside 110 112 113)
  (EntryCanon.query 70 112 113)))
def outerBound := all 110 (all 111 (imp (outside 110 111)
  (EntryCanon.query 71 110 111)))

def can : Seq [] (all 20 (all 21 (all 22 (iff (EntryCanon.query 20 21 22)
    (edge 20 21 22))))) :=
  ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩

def inj : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32
    (.generalize 33 (.generalize 34 Ordered.inject))))⟩

/-- Change the existential name in a separation instance without walking
the internals of the rank formula in an alpha-conversion algorithm. -/
def renameEx {p q : Formula} {a b : Nat} (h : Seq [] (ex a p))
    (s : q.allowed b a = true) (e : q.change b a = p) (f : (ex b q).occurs a = false) :
    Seq [] (ex b q) := by
  have d : Seq [all b (neg q)] (all b (neg q)) := Seq.top
  have t : Seq [all b (neg q)] (neg p) := by
    rw [← e]
    exact d.inst a s
  exact Seq.deny (Seq.gen a t (by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact f)) h.weak

private def matrix (p : Formula) (a b : Nat) :=
  all 0 (iff (mem 0 b) (conj (mem 0 a) p))

private def separate (p : Formula) (a b : Nat)
    (ok : (ex p.subset p.defining).allowed p.domain a = true)
    (inst : (ex p.subset p.defining).change p.domain a = ex p.subset (matrix p a p.subset))
    (safe : (matrix p a b).allowed b p.subset = true)
    (rename : (matrix p a b).change b p.subset = matrix p a p.subset)
    (free : (ex b (matrix p a b)).occurs p.subset = false) :
    Tree (ex b (matrix p a b)) := by
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (matrix p a p.subset)) := by
    rw [← inst]
    exact h.inst a ok
  exact (renameEx z safe rename free).proof

def innerExists : Tree (ex 111 (row 110 111)) :=
  separate (inner 110 0) 70 111 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def innerIdentify : Rule (inner 110 16) (imp (op 16 112 113) (inside 110 112 113)) := by
  have idp : Seq [] (imp (op 16 102 103) (imp (op 16 112 113)
      (conj (eq 102 112) (eq 103 113)))) :=
    ((((inj.inst 16 (by decide)).inst 102 (by decide)).inst 103
      (by decide)).inst 112 (by decide)).inst 113 (by decide)
  let Γ := [op 16 112 113,inner 110 16]
  have m : Seq Γ (inner 110 16) := Seq.top.weak
  have h : Seq Γ (inside 110 112 113) := by
    apply Seq.obtainEx m _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let z := conj (op 16 102 103) (inside 110 102 103)
    let Δ := z::ex 103 z::Γ
    have u : Seq Δ z := Seq.top
    have e := ((Seq.mp.liftTree idp.proof).mp u.first).mp Seq.top.weak.weak
    have a : Seq Δ (inside 110 112 103) := eqMove e.first u.second (by decide)
    exact eqMove e.second a (by decide)
  exact h.intro.intro.proof

private def innerPair : Rule (inside 110 112 113) (imp (op 16 112 113) (inner 110 16)) := by
  let Γ := [op 16 112 113,inside 110 112 113]
  let a := conj (op 16 102 103) (inside 110 102 103)
  let n := all 102 (neg (ex 103 a))
  have h : Seq (n::Γ) n := Seq.top
  have j : Seq (n::Γ) (neg (ex 103 (conj (op 16 112 103) (inside 110 112 103)))) :=
    h.inst 112 (by decide)
  have k : Seq (n::Γ) (all 103 (neg (conj (op 16 112 103) (inside 110 112 103)))) := Seq.dne j
  have u : Seq (n::Γ) (neg (conj (op 16 112 113) (inside 110 112 113))) :=
    k.inst 113 (by decide)
  exact (Seq.deny (Seq.pair Seq.top.weak Seq.top.weak.weak) u).intro.intro.proof

def innerRead : Rule (row 110 111) (imp innerBound (all 112 (all 113
    (iff (edge 111 112 113) (inside 110 112 113))))) := by
  let Γ := [innerBound,row 110 111]
  have d : Seq Γ (row 110 111) := Seq.top.weak
  have b : Seq Γ innerBound := Seq.top
  have k : Seq [] (iff (EntryCanon.query 111 112 113) (edge 111 112 113)) :=
    ((can.inst 111 (by decide)).inst 112 (by decide)).inst 113 (by decide)
  have c := Seq.mp.liftTree (Δ := Γ) k.proof
  have a : Seq Γ (iff (mem 16 111) (conj (mem 16 70) (inner 110 16))) :=
    d.inst 16 (by decide)
  have f : Seq Γ (imp (edge 111 112 113) (inside 110 112 113)) := by
    apply Seq.intro
    apply Seq.obtainEx (c.second.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 16 111) (op 16 112 113)
    have t : Seq (z::edge 111 112 113::Γ) z := Seq.top
    exact ((Seq.mp.liftTree innerIdentify).mp (a.first.weak.weak.mp t.first).second).mp t.second
  have v : Seq Γ (imp (inside 110 112 113) (edge 111 112 113)) := by
    apply Seq.intro
    apply c.first.weak.mp
    apply Seq.obtainEx (b.spec.spec.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 16 70) (op 16 112 113)
    have t : Seq (z::inside 110 112 113::Γ) z := Seq.top
    have u := ((Seq.mp.liftTree innerPair).mp Seq.top.weak).mp t.second
    exact Seq.witness 16 (Seq.pair (a.second.weak.weak.mp (Seq.pair t.first u)) t.second)
  exact (Seq.gen 112 (Seq.gen 113 (Seq.pair f v)
    (clearSlots (by decide))) (clearSlots (by decide))).intro.intro.proof

def outerExists : Tree (ex 58 table) :=
  separate (outer 0) 71 58 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def outerIdentify : Rule (outer 16) (imp (op 16 110 111) (outside 110 111)) := by
  have idp : Seq [] (imp (op 16 104 105) (imp (op 16 110 111)
      (conj (eq 104 110) (eq 105 111)))) :=
    ((((inj.inst 16 (by decide)).inst 104 (by decide)).inst 105
      (by decide)).inst 110 (by decide)).inst 111 (by decide)
  let Γ := [op 16 110 111,outer 16]
  have m : Seq Γ (outer 16) := Seq.top.weak
  have h : Seq Γ (outside 110 111) := by
    apply Seq.obtainEx m _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    let z := conj (op 16 104 105) (outside 104 105)
    let Δ := z::ex 105 z::Γ
    have u : Seq Δ z := Seq.top
    have e := ((Seq.mp.liftTree idp.proof).mp u.first).mp Seq.top.weak.weak
    have a : Seq Δ (outside 110 105) := eqMove e.first u.second (by decide)
    exact eqMove e.second a (by decide)
  exact h.intro.intro.proof

private def outerPair : Rule (outside 110 111) (imp (op 16 110 111) (outer 16)) := by
  let Γ := [op 16 110 111,outside 110 111]
  let a := conj (op 16 104 105) (outside 104 105)
  let n := all 104 (neg (ex 105 a))
  have h : Seq (n::Γ) n := Seq.top
  have j : Seq (n::Γ) (neg (ex 105 (conj (op 16 110 105) (outside 110 105)))) :=
    h.inst 110 (by decide)
  have k : Seq (n::Γ) (all 105 (neg (conj (op 16 110 105) (outside 110 105)))) := Seq.dne j
  have u : Seq (n::Γ) (neg (conj (op 16 110 111) (outside 110 111))) :=
    k.inst 111 (by decide)
  exact (Seq.deny (Seq.pair Seq.top.weak Seq.top.weak.weak) u).intro.intro.proof

def outerRead : Rule (table) (imp outerBound (all 110 (all 111
    (iff (edge 58 110 111) (outside 110 111))))) := by
  let Γ := [outerBound,table]
  have d : Seq Γ (table) := Seq.top.weak
  have b : Seq Γ outerBound := Seq.top
  have k : Seq [] (iff (EntryCanon.query 58 110 111) (edge 58 110 111)) :=
    ((can.inst 58 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have c := Seq.mp.liftTree (Δ := Γ) k.proof
  have a : Seq Γ (iff (mem 16 58) (conj (mem 16 71) (outer 16))) :=
    d.inst 16 (by decide)
  have f : Seq Γ (imp (edge 58 110 111) (outside 110 111)) := by
    apply Seq.intro
    apply Seq.obtainEx (c.second.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 16 58) (op 16 110 111)
    have t : Seq (z::edge 58 110 111::Γ) z := Seq.top
    exact ((Seq.mp.liftTree outerIdentify).mp (a.first.weak.weak.mp t.first).second).mp t.second
  have v : Seq Γ (imp (outside 110 111) (edge 58 110 111)) := by
    apply Seq.intro
    apply c.first.weak.mp
    apply Seq.obtainEx (b.spec.spec.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
    let z := conj (mem 16 71) (op 16 110 111)
    have t : Seq (z::outside 110 111::Γ) z := Seq.top
    have u := ((Seq.mp.liftTree outerPair).mp Seq.top.weak).mp t.second
    exact Seq.witness 16 (Seq.pair (a.second.weak.weak.mp (Seq.pair t.first u)) t.second)
  exact (Seq.gen 110 (Seq.gen 111 (Seq.pair f v)
    (clearSlots (by decide))) (clearSlots (by decide))).intro.intro.proof


def rowUnique : Rule (row 110 111) (imp (row 110 112) (eq 111 112)) := by
  let Γ := [row 110 112,row 110 111]
  have i : Seq Γ (row 110 111) := Seq.top.weak
  have j : Seq Γ (row 110 112) := Seq.top
  have e : Seq Γ (imp (all 2 (iff (mem 2 111) (mem 2 112))) (eq 111 112)) :=
    ((Seq.ax .ext).inst 111 (by decide)).inst 112 (by decide)
  have k : Seq Γ (all 0 (iff (mem 0 111) (mem 0 112))) :=
    Seq.gen 0 (Seq.pair
      (Seq.intro (j.spec.second.weak.mp (i.spec.first.weak.mp Seq.top)))
      (Seq.intro (i.spec.second.weak.mp (j.spec.first.weak.mp Seq.top))))
      (clearSlots (by decide))
  exact (e.mp (Seq.gen 2 (k.inst 2 (by decide)) (clearSlots (by decide)))).intro.intro.proof

def presentation := all 110 (all 111 (iff (edge Diagonal.cuts 110 111) (outside 110 111)))

def totalRows : Rule presentation rows := by
  let Γ := [row 110 111,elt 110,presentation]
  have h : Seq Γ presentation := Seq.top.weak.weak
  have e : Seq Γ (edge 58 110 111) := h.spec.spec.second.mp (Seq.pair Seq.top.weak Seq.top)
  have k : Seq Γ (iff (edge 58 110 112) (outside 110 112)) :=
    h.spec.inst 112 (by decide)
  have u := Seq.intro (((Seq.mp.liftTree (Δ := edge 58 110 112::Γ)
    rowUnique).mp Seq.top.weak).mp (k.first.weak.mp Seq.top).second)
  have z := Seq.witness 111 (Seq.pair e (Seq.gen 112 u (clearSlots (by decide))))
  have d := Seq.obtainEx (Seq.mp.liftTree (Δ := [elt 110,presentation]) innerExists)
    z (clearSlots (by decide)) (by decide)
  exact (Seq.gen 110 d.intro (clearSlots (by decide))).intro.proof

def bothBounds := conj (all 110 innerBound) outerBound
def output := conj rows cutsLaw

def fromBounds : Rule bothBounds (ex Diagonal.cuts output) := by
  let Γ := [table,bothBounds]
  have b : Seq Γ bothBounds := Seq.top.weak
  have p : Seq Γ presentation := ((Seq.mp.liftTree outerRead).mp Seq.top).mp b.second
  have a : Seq (edge 58 110 111::Γ) (outside 110 111) := p.spec.spec.first.weak.mp Seq.top
  have u := ((Seq.mp.liftTree innerRead).mp a.second).mp b.first.spec.weak
  have v : Seq Γ cutsLaw := Seq.gen 110 (Seq.gen 111 (Seq.pair a.first u).intro
    (clearSlots (by decide))) (clearSlots (by decide))
  have w := Seq.witness 58 (Seq.pair ((Seq.mp.liftTree totalRows).mp p) v)
  exact (Seq.obtainEx (Seq.mp.liftTree (Δ := [bothBounds]) outerExists) w
    (clearSlots (by decide)) (by decide)).intro.proof

/-- The only external facts used to construct the envelopes. -/
def premise := conj (coords g) (Height.clean g)
def envelopes := ex 70 (ex 71 bothBounds)

def assemble (build : Rule premise envelopes) : Rule powers (ex Diagonal.cuts system) := by
  have p : Seq [powers] powers := Seq.top
  have y : Seq [powers] selected := p.first.first
  have c : Seq [powers] carrierData := y.first.first.first.first
  have t : Seq [powers] premise := Seq.pair y.second.second
    c.second.second.second.second.second.first
  have u := (Seq.mp.liftTree build).mp t
  have w := forgetOne 70 (by decide) (forgetOne 71 (by decide) fromBounds)
  have z : Seq [powers] (ex 58 output) := (Seq.mp.liftTree w).mp u
  have h : Seq [output,powers] system := Seq.pair Seq.top.weak Seq.top
  exact (Seq.obtainEx z (Seq.witness 58 h) (clearSlots (by decide)) (by decide)).intro.proof

end LTF.UG4.Cuts
