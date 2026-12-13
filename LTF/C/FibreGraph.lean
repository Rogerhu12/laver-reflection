import LTF.C.GeometryCuts
import LTF.C.MixedSpace

/-! The field of H is bounded by P(D) × (eta + 1).  The bound on a
realized value uses uniqueness at gamma in the eligible pool. Merely
having some bounded value for the same representative would not suffice. -/
namespace LTF.C.Hilbert.C2.Geometry.FibreGraph
open Formula Ordered
open Height (D gamma pool clean)
open HeightFibres (fibre representation)
open Descent (A H edge)
open EntryCanon (query)
open IdentityDiagonal (rankData)
open CutSet (power part subTrace)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def traceBound : Rule rankData (imp power (imp (clean 110) (mem 110 60))) := by
  let Γ := [clean 110,power,rankData]
  have p : Seq Γ power := Seq.top.weak
  have a : Seq Γ rankData := Seq.top.weak.weak
  have k := (Seq.mp.liftTree SegmentQuery.asCells).mp ((Seq.mp.liftTree IdentityDiagonal.cells).mp a)
  have h : Seq Γ (iff (mem 110 60) (part 110)) := p.inst 110 (by decide)
  exact (h.second.mp (((Seq.mp.liftTree subTrace).mp k).mp Seq.top)).intro.intro.intro.proof

private def valueLaw := all 110 (imp (mem 110 pool)
  (imp (edge 110 gamma 112) (mem 112 A)))

private def body := conj (valid 108 106) (conj (agrees 110 108)
  (conj (edge 110 27 106) (all 109 (imp (edge 110 27 109) (eq 109 106)))))

private def bound : Rule (succAt 90 A) (imp (edge 110 gamma 112)
    (imp (eligible 110) (mem 112 A))) := by
  let Γ := [body,edge 110 gamma 112,succAt 90 A]
  have h : Seq Γ body := Seq.top
  have b : Seq Γ (succAt 90 A) := Seq.top.weak.weak
  have s : Seq Γ (iff (mem 106 A) (imp (neg (mem 106 90)) (eq 106 90))) :=
    b.inst 106 (by decide)
  have t : Seq Γ (imp (edge 110 gamma 112) (eq 112 106)) :=
    h.second.second.second.inst 112 (by decide)
  have e := t.mp Seq.top.weak
  have y : Seq Γ (mem 112 A) :=
    Seq.raa (s.second.mp h.first.first).weak
      (((Seq.ax (.eqChange 112 106 (neg (mem 112 A)) (by decide))).mp e.weak).mp Seq.top)
  exact (Height.unpack [106,107,108] y (by decide)).intro.intro.intro.proof

private def every : Rule poolLaw (imp (succAt 90 A) valueLaw) := by
  let Γ := [edge 110 gamma 112,mem 110 pool,succAt 90 A,poolLaw]
  have p : Seq Γ poolLaw := Seq.top.weak.weak.weak
  have d := (p.spec.first.mp Seq.top.weak).second
  have k := (((Seq.mp.liftTree bound).mp (Seq.top.weak.weak : Seq Γ (succAt 90 A))).mp Seq.top).mp d
  exact (Seq.gen 110 k.intro.intro (fresh (by decide +kernel))).intro.intro.proof

def basis := conj rankData (conj poolLaw (succAt 90 A))
def square := all 110 (all 112 (imp (fibre 110 112) (query 62 110 112)))

private def contain : Rule basis (imp power (imp MixedSpace.rectangle square)) := by
  let Γ := [fibre 110 112,MixedSpace.rectangle,power,basis]
  have p : Seq Γ power := Seq.top.weak.weak
  have b : Seq Γ basis := Seq.top.weak.weak.weak
  have f : Seq Γ (fibre 110 112) := Seq.top
  have r : Seq Γ MixedSpace.rectangle := Seq.top.weak
  have t := (((Seq.mp.liftTree traceBound).mp b.first).mp p).mp f.first
  have h := ((Seq.mp.liftTree every).mp b.second.first).mp b.second.second
  have c : Seq Γ (imp (mem 111 pool) (imp (edge 111 gamma 112) (mem 112 A))) :=
    h.inst 111 (by decide)
  have y : Seq Γ (mem 112 A) := by
    apply Seq.obtainEx f.second _ (fresh (by decide +kernel)) (by decide)
    have v : Seq (representation 110 111 112::Γ) (representation 110 111 112) := Seq.top
    exact (c.weak.mp v.first).mp v.second.second
  have u := r.spec.spec.mp (Seq.pair t y)
  have w := Seq.gen 112 u.intro (fresh (by decide +kernel))
  exact (Seq.gen 110 w (fresh (by decide +kernel))).intro.intro.intro.proof

private def entry (w x y : Nat) := conj (op w x y) (fibre x y)
private def keep (w : Nat) := ex 67 (ex 68 (entry w 67 68))
private def definition := all 0 (iff (mem 0 H) (conj (mem 0 62) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain 62
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst 62 (by decide +kernel)).proof

private def separateGraph : Tree (ex H definition) :=
  Tree.mp (Alpha.sound 4 raw (ex H definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 67 68) (imp (op 16 110 112)
    (conj (eq 67 110) (eq 68 112)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 67 68) (imp (op 16 110 112)
      (conj (eq 67 110) (eq 68 112)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 67 (by decide)).inst 68 (by decide)).inst
      110 (by decide)).inst 112 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 110 112) (fibre 110 112))) := by
  let Γ := [op 16 110 112,keep 16]
  have o : Seq Γ (op 16 110 112) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (fibre 110 112) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 67 68::ex 68 (entry 16 67 68)::Γ
    have a : Seq Δ (entry 16 67 68) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (fibre 110 68) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 110 112) (keep 16)) := by
  let p := entry 16 110 112
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 110 (ex 112 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 110 (Seq.witness 112 a))).intro.proof

private def ctx := [definition,square]
private def test : Seq ctx (iff (mem 16 H) (conj (mem 16 62) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query H 110 112) (fibre 110 112)) := by
  apply Seq.intro
  let q := query H 110 112
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 H) (op 16 110 112)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (fibre 110 112) (query H 110 112)) := by
  have l : Seq ctx square := Seq.top.weak
  apply Seq.intro
  have m : Seq (fibre 110 112::ctx) (fibre 110 112) := Seq.top
  apply Seq.obtainEx (l.spec.spec.weak.mp m) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 62) (op 16 110 112)
  have b : Seq (p::fibre 110 112::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp square (imp definition fibres)) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query H 110 112) (edge H 110 112)) :=
    (((Seq.mp.liftTree g).inst H (by decide)).inst 110 (by decide)).inst 112 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 112 u (fresh (by decide +kernel))
  exact (Seq.gen 110 v (fresh (by decide +kernel))).intro.intro.proof

def build : Rule basis (ex H fibres) := by
  have p : Seq [basis] (ex 60 power) := Alpha.convert ((Seq.ax .power).inst D (by decide)) (by decide)
  have h : Seq [basis] (imp power (imp MixedSpace.rectangle square)) := ⟨contain⟩
  have d : Seq [basis] (ex H fibres) := by
    apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree MixedSpace.mixed) _ (fresh (by decide +kernel)) (by decide)
    have s := (h.weak.weak.mp Seq.top.weak).mp Seq.top
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness H (((Seq.mp.liftTree read).mp s.weak).mp Seq.top)
  exact d.intro.proof

#print axioms build
end LTF.C.Hilbert.C2.Geometry.FibreGraph
