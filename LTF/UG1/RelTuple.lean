import LTF.UG1.RelRange

/-! Extend a tuple by one fresh coordinate naming the restricting set.
The coordinate is the internal ordinal n, including when n is zero. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

def padded (s t d v : Nat) := conj (Tuple.maps t 70 v)
  (conj (query t 100 d) (agreesOn s t 100))

def splitCase {Γ : List Formula} {p q r : Formula} (u : Seq Γ (imp (neg p) q))
    (a : Seq (p::Γ) r) (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

def back {Γ : List Formula} {p : Formula} {i j : Nat} (e : Seq Γ (eq i j))
    (h : Seq Γ (p.change i j)) (ok : p.allowed i j = true) : Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

def preserveAt (s t n : Nat) := imp (agreesOn t s n)
  (imp (Coordinate.total s n) (Coordinate.total t n))
def preserves := Tree.generalize 52 (Tree.generalize 53
  (Tree.generalize 51 TruncatedMap.preserves))

def succMember (i : Nat) := iff (mem i 70) (imp (neg (mem i 100)) (eq i 100))
def newIndex : Rule (succAt 100 70) (mem 100 70) := by
  have h : Seq [succAt 100 70] (succAt 100 70) := Seq.top
  have u : Seq [succAt 100 70] (succMember 100) := h.inst 100 (by decide +kernel)
  exact (u.second.mp (Seq.intro (Seq.ax (.refl 100)))).intro.proof

def extensionData := conj (succAt 100 70) (conj inside (Tuple.maps 104 100 30))
private def pair := op 76 100 30
private def add := Junk.add 104 76 74
private def ctx := [add,pair,extensionData]
private def newCell (i v : Nat) := conj (eq i 100) (eq v 30)
private def casesAt (i v : Nat) := imp (query 74 i v)
  (imp (neg (query 104 i v)) (newCell i v))

private def classify : Seq ctx (all 36 (all 37 (casesAt 36 37))) := by
  let Γ := [query 74 36 37,add,pair,extensionData]
  have d : Seq Γ add := Seq.top.weak
  have p : Seq Γ pair := Seq.top.weak.weak
  have u : Seq Γ (conj (imp (mem 16 104) (mem 16 74))
      (imp (mem 16 74) (imp (neg (mem 16 104)) (eq 16 76)))) :=
    d.second.inst 16 (by decide +kernel)
  have k : Seq Γ (imp (op 76 36 37) (imp pair (newCell 36 37))) :=
    (((((Seq.mp.liftTree inject).inst 76 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37
      (by decide +kernel)).inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have z : Seq Γ (imp (neg (query 104 36 37)) (newCell 36 37)) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (mem 16 74) (op 16 36 37)
    have a : Seq (w::Γ) w := Seq.top
    have n : Seq (neg (query 104 36 37)::w::Γ) (neg (query 104 36 37)) := Seq.top
    have b : Seq (neg (query 104 36 37)::w::Γ) (neg (mem 16 104)) :=
      Seq.deny (Seq.witness 16 (Seq.pair Seq.top a.second.weak.weak)) n.weak
    have e := (u.second.weak.weak.mp a.first.weak).mp b
    have c : Seq (neg (query 104 36 37)::w::Γ) (op 76 36 37) :=
      eqMove e a.second.weak (by decide +kernel)
    exact Seq.intro ((k.weak.weak.mp c).mp p.weak.weak)
  exact Seq.gen 36 (Seq.gen 37 z.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def agrees : Seq ctx (agreesOn 104 74 100) := by
  let Γ := mem 37 100::ctx
  have d : Seq Γ add := Seq.top.weak
  have u : Seq Γ (conj (imp (mem 16 104) (mem 16 74))
      (imp (mem 16 74) (imp (neg (mem 16 104)) (eq 16 76)))) :=
    d.second.inst 16 (by decide +kernel)
  have a : Seq Γ (imp (query 104 37 38) (query 74 37 38)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 16 (Seq.pair (u.first.weak.weak.mp Seq.top.first) Seq.top.second)
  have k : Seq Γ (casesAt 37 38) := by
    have s : Seq Γ (all 36 (all 38 (casesAt 36 38))) := fastConvert classify.weak (by decide +kernel)
    exact (s.inst 37 (by decide +kernel)).spec
  have n : Seq Γ (neg (mem 100 100)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 100 (by decide +kernel)
  have b : Seq Γ (imp (query 74 37 38) (query 104 37 38)) := by
    have e := ((k.weak.mp Seq.top).weak.mp Seq.top).first
    have m : Seq Γ (mem 37 100) := Seq.top
    exact Seq.intro (Seq.raa (eqMove e m.weak.weak rfl) n.weak.weak)
  exact Seq.gen 37 (Seq.gen 38 (Seq.pair a b) (clearSlots (by decide +kernel))).intro
    (clearSlots (by decide +kernel))

private def clean : Seq ctx (all 36 (imp (mem 36 74)
    (ex 37 (ex 38 (conj (mem 37 70) (op 36 37 38)))))) := by
  let Γ := mem 36 74::ctx
  let goal := ex 37 (ex 38 (conj (mem 37 70) (op 36 37 38)))
  have d : Seq Γ add := Seq.top.weak
  have p : Seq Γ pair := Seq.top.weak.weak
  have h : Seq Γ extensionData := Seq.top.weak.weak.weak
  have u : Seq Γ (conj (imp (mem 36 104) (mem 36 74))
      (imp (mem 36 74) (imp (neg (mem 36 104)) (eq 36 76)))) :=
    d.second.inst 36 (by decide +kernel)
  have a : Seq (mem 36 104::Γ) goal := by
    have s : Seq Γ (succMember 37) := h.first.inst 37 (by decide +kernel)
    apply Seq.obtainEx (h.second.second.first.first.spec.weak.mp Seq.top) _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (mem 37 100) (op 36 37 38)
    have c : Seq (w::ex 38 w::mem 36 104::Γ) w := Seq.top
    have i := s.second.weak.weak.weak.mp (Seq.intro (Seq.boom c.first.weak Seq.top))
    exact Seq.witness 37 (Seq.witness 38 (Seq.pair i c.second))
  have b : Seq (eq 36 76::Γ) goal := by
    have m := (Seq.mp.liftTree newIndex).mp h.first
    have e : Seq (eq 36 76::Γ) (eq 36 76) := Seq.top
    have c : Seq (eq 36 76::Γ) (op 36 100 30) := back e p.weak (by decide +kernel)
    exact existsAt 100 (existsAt 30 (Seq.pair m.weak c) (by decide +kernel)) (by decide +kernel)
  exact Seq.gen 36 (splitCase (u.second.mp Seq.top) a b).intro (clearSlots (by decide +kernel))

private def value (i v : Nat) := conj (query 74 i v)
  (all 38 (imp (query 74 i 38) (eq v 38)))

private def endpoint : Seq ctx (value 100 30) := by
  have d : Seq ctx add := Seq.top
  have p : Seq ctx pair := Seq.top.weak
  have h : Seq ctx extensionData := Seq.top.weak.weak
  have x : Seq ctx (query 74 100 30) := existsAt 76 (Seq.pair d.first p) (by decide +kernel)
  have y : Seq ctx (domainAt 104 100 100 38) :=
    ((((Seq.mp.liftTree inputAt).inst 104 (by decide +kernel)).inst 100 (by decide +kernel)).inst 100
      (by decide +kernel)).inst 38 (by decide +kernel)
  have v : Seq ctx (neg (mem 100 100)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 100 (by decide +kernel)
  have n := Seq.deny ((y.mp h.second.second.first).weak.mp Seq.top) v.weak
  have k : Seq ctx (casesAt 100 38) := (classify.inst 100 (by decide +kernel)).inst 38 (by decide +kernel)
  have e := ((k.weak.mp Seq.top).mp n.weak).second
  have r : Seq (query 74 100 38::ctx) (eq 30 38) := back e (Seq.ax (.refl 30)) rfl
  exact Seq.pair x (Seq.gen 38 r.intro (clearSlots (by decide +kernel)))

private def total : Seq ctx (Coordinate.total 74 70) := by
  have h : Seq ctx extensionData := Seq.top.weak.weak
  have v : Seq ctx (preserveAt 104 74 100) :=
    (((Seq.mp.liftTree preserves).inst 104 (by decide +kernel)).inst 74 (by decide +kernel)).inst 100 (by decide +kernel)
  have c : Seq ctx (agreesOn 74 104 100) := by
    have k := agrees.spec.weak.mp Seq.top
    have z := Seq.gen 38 (Seq.pair k.spec.second k.spec.first) (clearSlots (by decide +kernel))
    exact Seq.gen 37 z.intro (clearSlots (by decide +kernel))
  have a := (v.mp c).mp h.second.second.first.second
  have s : Seq ctx (succMember 36) := h.first.inst 36 (by decide +kernel)
  let Γ := mem 36 70::ctx
  have b : Seq (eq 36 100::Γ) (ex 37 (value 36 37)) := by
    have e : Seq (eq 36 100::Γ) (eq 36 100) := Seq.top
    have m : Seq (eq 36 100::Γ) (value 36 30) := back e endpoint.weak.weak (by decide +kernel)
    exact existsAt 30 m (by decide +kernel)
  have k := splitCase (s.first.weak.mp Seq.top) (a.spec.weak.weak.mp Seq.top) b
  exact Seq.gen 36 k.intro (clearSlots (by decide +kernel))

private def rangeBound : Seq ctx (all 36 (all 37 (imp (query 74 36 37) (mem 37 84)))) := by
  let Γ := query 74 36 37::ctx
  have h : Seq Γ extensionData := Seq.top.weak.weak.weak
  have a : Seq (query 104 36 37::Γ) (mem 37 84) :=
    h.second.first.second.spec.weak.mp (h.second.second.second.spec.spec.weak.mp Seq.top)
  have e : Seq (newCell 36 37::Γ) (newCell 36 37) := Seq.top
  have b : Seq (newCell 36 37::Γ) (mem 37 84) := back e.second h.second.first.first.weak rfl
  have k := splitCase (classify.spec.spec.weak.mp Seq.top) a b
  exact Seq.gen 36 (Seq.gen 37 k.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def extendTuple : Rule extensionData (ex 74 (padded 104 74 30 84)) := by
  have z : Seq ctx (padded 104 74 30 84) :=
    Seq.pair (Seq.pair (Seq.pair clean total) rangeBound) (Seq.pair endpoint.first agrees)
  let pairExists := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have t : Seq [extensionData] (all 31 (all 32 (ex 76 (op 76 31 32)))) :=
    fastConvert (Seq.mp.liftTree pairExists) (by decide +kernel)
  have p : Seq [extensionData] (ex 76 pair) := (t.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have a : Seq [pair,extensionData] (ex 74 add) :=
    fastConvert (((Seq.mp.liftTree Junk.adjoin).inst 104 (by decide +kernel)).inst 76
      (by decide +kernel)) (by decide +kernel)
  have k : Seq [extensionData] (ex 74 (padded 104 74 30 84)) := by
    apply Seq.obtainEx p _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx a (Seq.witness 74 z) (clearSlots (by decide +kernel)) (by decide +kernel)
  exact k.intro.proof

end LTF.UG1.Rel
