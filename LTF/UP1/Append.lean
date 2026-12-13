import LTF.UP1.First
import LTF.U1.Adjunction
import LTF.C.Ordered
import LTF.C.SlotPair

/-!
# Appending one ordered pair to a finite ordinal graph

The two graph conditions are the pair-domain check and the total
single-valued check of the arithmetic translation, with fixed local names.
The extension remembers both directions of the entry test on the old
domain. This allows a recursion step to reuse the old transition clauses.
-/
namespace LTF.UP1.Append
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open EntryCanon (query)
open Ordered (op)

def natural (i : Nat) := inductiveAtZero.change 0 i
def named (f d : Nat) := all 39 (imp (mem 39 f) (ex 40 (ex 41
  (conj (le 40 d) (conj (natural 41) (op 39 40 41))))))
def single (f i a : Nat) := all 41 (imp (query f i 41) (eq 41 a))
def total (f d : Nat) := all 39 (imp (le 39 d)
  (ex 40 (conj (query f 39 40) (single f 39 40))))
def graph (f d : Nat) := conj (named f d) (total f d)
def extendsAt (f g i a : Nat) := conj
  (imp (query f i a) (query g i a))
  (imp (query g i a) (imp (mem i 155) (query f i a)))
def agreement (f g : Nat) := all 39 (all 40 (extendsAt f g 39 40))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def reverse {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def casesAt {Γ : List Formula} {p q r : Formula}
    (h : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r) (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (h.weak.mp n)) Seq.top

private def clear (i : Nat) := neg (mem i i)

def irreflexive : Tree (Induction.result (clear 0)) := by
  have b : Seq [vacuous 4] (clear 4) :=
    (Seq.top : Seq [vacuous 4] (vacuous 4)).inst 4 (by decide)
  have z : Tree (Induction.base (clear 0)) := Tree.generalize 4 b.intro.proof
  let Γ := [mem 5 5,succAt 4 5,clear 4,natural 4]
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have t : Seq Γ (imp (natural 4) (transitive 4)) :=
    (Seq.mp.liftTree transitiveNatural).inst 4 (by decide)
  have u : Seq Γ (imp (mem 5 4) (all 2 (imp (mem 2 5) (mem 2 4)))) :=
    (t.mp Seq.top.weak.weak.weak).inst 5 (by decide)
  have v : Seq (mem 5 4::Γ) (imp (mem 4 5) (mem 4 4)) :=
    (u.weak.mp Seq.top).inst 4 (by decide)
  have a : Seq Γ (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have m := a.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have k : Seq Γ (iff (mem 5 5) (le 5 4)) := s.inst 5 (by decide)
  have e : Seq (eq 5 4::Γ) (mem 4 4) :=
    eqMove (Seq.top : Seq (eq 5 4::Γ) (eq 5 4)) m.weak rfl
  have l := casesAt (k.first.mp Seq.top) (v.mp m.weak) e
  have r := Seq.deny l (Seq.top.weak.weak : Seq Γ (clear 4))
  have w : Tree (Induction.onNaturals (clear 0)) :=
    Tree.generalize 4 (Seq.gen 5 r.intro (fresh (by decide))).intro.intro.proof
  exact Tree.mp (Tree.mp (Induction.guardedProof (clear 0)
    ⟨by decide,by decide,by decide,by decide⟩) z) w

private def injection := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
  (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))

private def old := conj (graph 60 156)
  (conj (succAt 156 155) (conj (natural 155) (natural 111)))
private def pair := op 61 155 111
private def adj := Junk.add 60 61 65
private def ctx := [adj,pair,old]

private def lawful : Seq ctx (clear 155) := by
  have h : Seq ctx old := Seq.top.weak.weak
  have t : Seq ctx (imp (natural 155) (clear 155)) :=
    (Seq.mp.liftTree irreflexive).inst 155 (by decide)
  exact t.mp h.second.second.first

private def inOld : Seq ctx (iff (mem 39 155) (le 39 156)) := by
  have h : Seq ctx old := Seq.top.weak.weak
  exact h.second.first.inst 39 (by decide)

private def oldBound : Rule (named 60 156)
    (all 39 (all 40 (imp (query 60 39 40) (le 39 156)))) := by
  let p := named 60 156
  let q := query 60 39 40
  let a := conj (mem 16 60) (op 16 39 40)
  let b := conj (le 42 156) (conj (natural 43) (op 16 42 43))
  have r : Seq [a,q,p] (ex 42 (ex 43 b)) := by
    have h : Seq [a,q,p] p := Seq.top.weak.weak
    have t : Seq [a,q,p] (imp (mem 16 60) (ex 40 (ex 41
        (conj (le 40 156) (conj (natural 41) (op 16 40 41)))))) :=
      h.inst 16 (by decide)
    exact convert (t.mp Seq.top.first) (by decide)
  have d : Seq [q,p] (le 39 156) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [b,ex 43 b,a,q,p]
    have x : Seq Γ b := Seq.top
    have y : Seq Γ a := Seq.top.weak.weak
    have t : Seq Γ (imp (op 16 42 43) (imp (op 16 39 40)
        (conj (eq 42 39) (eq 43 40)))) :=
      (((((Seq.mp.liftTree injection).inst 16 (by decide)).inst 42 (by decide)).inst
        43 (by decide)).inst 39 (by decide)).inst 40 (by decide)
    exact eqMove ((t.mp x.second.second).mp y.second).first x.first (by decide)
  have k := Seq.gen 40 d.intro (fresh (by decide))
  exact (Seq.gen 39 k (fresh (by decide))).intro.proof

private def last : Seq ctx (query 65 155 111) := by
  have a : Seq ctx adj := Seq.top
  have b : Seq ctx pair := Seq.top.weak
  let t := all 16 (neg (conj (mem 16 65) (op 16 155 111)))
  apply Seq.deny (Seq.pair a.first b).weak
  exact (Seq.top : Seq (t::ctx) t).inst 61 (by decide)

private def push : Seq ctx (imp (query 60 39 40) (query 65 39 40)) := by
  have a : Seq ctx adj := Seq.top
  have k : Seq ctx (conj (imp (mem 16 60) (mem 16 65))
      (imp (mem 16 65) (imp (neg (mem 16 60)) (eq 16 61)))) :=
    a.second.inst 16 (by decide)
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact Seq.witness 16 (Seq.pair (k.first.weak.weak.mp Seq.top.first) Seq.top.second)

private def forward : Seq ctx (all 39 (all 40 (imp (query 60 39 40) (query 65 39 40)))) :=
  Seq.gen 39 (Seq.gen 40 push (fresh (by decide))) (fresh (by decide))

private def splitCell : Seq ctx (all 39 (all 40 (imp (query 65 39 40)
    (imp (neg (query 60 39 40)) (conj (eq 39 155) (eq 40 111)))))) := by
  have a : Seq ctx adj := Seq.top
  have k : Seq ctx (conj (imp (mem 16 60) (mem 16 65))
      (imp (mem 16 65) (imp (neg (mem 16 60)) (eq 16 61)))) :=
    a.second.inst 16 (by decide)
  apply Seq.gen 39 _ (fresh (by decide))
  apply Seq.gen 40 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.obtainEx Seq.top.weak _ (fresh (by decide)) (by decide)
  let c := conj (mem 16 65) (op 16 39 40)
  let Γ := c::neg (query 60 39 40)::query 65 39 40::ctx
  have x : Seq Γ c := Seq.top
  have y : Seq Γ pair := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (neg (mem 16 60)) :=
    Seq.deny (Seq.witness 16 (Seq.pair Seq.top x.second.weak)) Seq.top.weak.weak
  have e := (k.second.weak.weak.weak.mp x.first).mp n
  have u : Seq Γ (op 61 39 40) := eqMove e x.second (by decide)
  have t : Seq Γ (imp (op 61 39 40) (imp pair (conj (eq 39 155) (eq 40 111)))) :=
    (((((Seq.mp.liftTree injection).inst 61 (by decide)).inst 39 (by decide)).inst
      40 (by decide)).inst 155 (by decide)).inst 111 (by decide)
  exact (t.mp u).mp y

private def agrees : Seq ctx (agreement 60 65) := by
  let Γ := mem 39 155::query 65 39 40::ctx
  have a : Seq Γ (mem 39 155) := Seq.top
  have b : Seq Γ (query 65 39 40) := Seq.top.weak
  have e := splitCell.spec.spec.weak.weak.mp b
  have u : Seq (neg (query 60 39 40)::Γ) (mem 155 155) :=
    eqMove (e.weak.mp Seq.top).first a.weak rfl
  have p := Seq.raa u lawful.weak.weak.weak
  have k := Seq.gen 40 (Seq.pair push p.intro.intro) (fresh (by decide))
  exact Seq.gen 39 k (fresh (by decide))

private def atLast : Seq ctx (single 65 155 111) := by
  have h : Seq ctx old := Seq.top.weak.weak
  have b : Seq ctx (imp (query 60 155 41) (le 155 156)) :=
    (((Seq.mp.liftTree oldBound).mp h.first.first).inst 155 (by decide)).inst 41 (by decide)
  have c : Seq ctx (iff (mem 155 155) (le 155 156)) := h.second.first.inst 155 (by decide)
  have n : Seq ctx (neg (query 60 155 41)) :=
    Seq.deny (c.second.weak.mp (b.weak.mp Seq.top)) lawful.weak
  have t : Seq ctx (imp (query 65 155 41)
      (imp (neg (query 60 155 41)) (conj (eq 155 155) (eq 41 111)))) :=
    (splitCell.inst 155 (by decide)).inst 41 (by decide)
  exact Seq.gen 41 ((t.weak.mp Seq.top).mp n.weak).second.intro (fresh (by decide))

private def exposed (f i : Nat) := ex 40 (conj (query f i 40) (single f i 40))
private def atOld : Seq (mem 39 155::ctx) (exposed 65 39) := by
  have h : Seq ctx old := Seq.top.weak.weak
  have y : Seq (mem 39 155::ctx) (mem 39 155) := Seq.top
  have a := h.first.second.spec.weak.mp (inOld.first.weak.mp y)
  apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
  let v := conj (query 60 39 40) (single 60 39 40)
  let Γ := v::mem 39 155::ctx
  have p : Seq Γ v := Seq.top
  have k : Seq Γ (extendsAt 60 65 39 41) := agrees.spec.weak.weak.inst 41 (by decide)
  have u : Seq Γ (single 65 39 40) := by
    apply Seq.gen 41 _ (fresh (by decide))
    apply Seq.intro
    exact p.second.spec.weak.mp ((k.second.weak.mp Seq.top).mp y.weak.weak)
  exact Seq.witness 40 (Seq.pair (push.weak.weak.mp p.first) u)

private def totality : Seq ctx (total 65 155) := by
  have b : Seq ctx (exposed 65 155) := by
    let t := all 40 (neg (conj (query 65 155 40) (single 65 155 40)))
    apply Seq.deny (Seq.pair last atLast).weak
    exact (Seq.top : Seq (t::ctx) t).inst 111 (by decide)
  have u : Seq (eq 39 155::ctx) (exposed 65 39) :=
    eqMove (reverse (Seq.top : Seq (eq 39 155::ctx) (eq 39 155))) b.weak (by decide)
  let Γ := le 39 155::ctx
  have x : Seq Γ (le 39 155) := Seq.top
  have w := casesAt x (atOld.intro.weak.weak.mp Seq.top) (u.intro.weak.weak.mp Seq.top)
  exact Seq.gen 39 w.intro (fresh (by decide))

private def row (d : Nat) := ex 40 (ex 41
  (conj (le 40 d) (conj (natural 41) (op 39 40 41))))

private def existing : Seq (mem 39 60::ctx) (row 155) := by
  have h : Seq ctx old := Seq.top.weak.weak
  apply Seq.obtainEx (h.first.first.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let b := conj (le 40 156) (conj (natural 41) (op 39 40 41))
  let Γ := b::ex 41 b::mem 39 60::ctx
  have z : Seq Γ b := Seq.top
  have u : Seq Γ (iff (mem 40 155) (le 40 156)) :=
    h.second.first.weak.weak.weak.inst 40 (by decide)
  have m := u.second.mp z.first
  have l : Seq Γ (le 40 155) := Seq.intro (Seq.boom m.weak Seq.top)
  exact Seq.witness 40 (Seq.witness 41 (Seq.pair l z.second))

private def newRow : Seq (eq 39 61::ctx) (row 155) := by
  let Γ := eq 39 61::ctx
  have h : Seq Γ old := Seq.top.weak.weak.weak
  have p : Seq Γ pair := Seq.top.weak.weak
  have e : Seq Γ (eq 39 61) := Seq.top
  have u : Seq Γ (op 39 155 111) := eqMove (reverse e) p (by decide)
  have l : Seq Γ (le 155 155) := Seq.intro (Seq.ax (.refl 155))
  let b := conj (le 155 155) (conj (natural 41) (op 39 155 41))
  have d : Seq Γ (ex 41 b) := by
    apply Seq.deny (Seq.pair l (Seq.pair h.second.second.second u)).weak
    exact (Seq.top : Seq (all 41 (neg b)::Γ) (all 41 (neg b))).inst 111 (by decide)
  let c := all 40 (neg (ex 41
    (conj (le 40 155) (conj (natural 41) (op 39 40 41)))))
  apply Seq.deny d.weak
  exact (Seq.top : Seq (c::Γ) c).inst 155 (by decide)

private def names : Seq ctx (named 65 155) := by
  have a : Seq ctx adj := Seq.top
  have k : Seq ctx (conj (imp (mem 39 60) (mem 39 65))
      (imp (mem 39 65) (imp (neg (mem 39 60)) (eq 39 61)))) :=
    a.second.inst 39 (by decide)
  have y : Seq (mem 39 65::ctx) (mem 39 65) := Seq.top
  have r := casesAt (k.second.weak.mp y) (existing.intro.weak.weak.mp Seq.top)
    (newRow.intro.weak.weak.mp Seq.top)
  exact Seq.gen 39 r.intro (fresh (by decide))

def extend : Rule (conj (graph 60 156) (conj (succAt 156 155)
    (conj (natural 155) (natural 111))))
    (ex 65 (conj (graph 65 155) (conj (query 65 155 111) (agreement 60 65)))) := by
  let t := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have p : Seq [old] (ex 61 pair) :=
    convert (((Seq.mp.liftTree t).inst 155 (by decide)).inst 111 (by decide)) (by decide)
  have s : Seq [pair,old] (ex 65 adj) := (Seq.mp.liftTree Junk.adjoin).spec.spec
  have d := Seq.witness 65 (Seq.pair (Seq.pair names totality) (Seq.pair last agrees))
  have r := Seq.obtainEx s d (fresh (by decide)) (by decide)
  exact (Seq.obtainEx p r (fresh (by decide)) (by decide)).intro.proof

end LTF.UP1.Append
