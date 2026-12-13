import LTF.C.TraceExistence

/-!
# The diagonal, the unit and the generating trace

Build the identity graph by separation and take its clean restriction.
Its exact edge law holds for arbitrary coordinates, including outputs
outside D. Then produce the two carrier elements at their stage slots.
-/
namespace LTF.C.Hilbert.TraceIdentity
open Formula
open Height (D F B T cell clean describes cut pool)
open Descent (edge I)
open EntryCanon (query)
open Ordered (op)
open TraceCarrier (law eligible)
open Stage (elt g)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def back {Γ : List Formula} {p : Formula} {i j : Nat}
    (e : Seq Γ (eq i j)) (d : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp
    ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp d

private def entry (w x : Nat) := conj (mem x D) (op w x x)
private def keepAt (w : Nat) := ex 35 (entry w 35)
private def mask := keepAt 0
private def defining := all 0 (iff (mem 0 B) (conj (mem 0 D) mask))
private def ctx := [defining,LevelQuery.cells D]

private def separate : Tree (ex B defining) := by
  let s := all mask.domain (ex mask.subset mask.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation mask))⟩
  have z : Seq [] (ex 39 (all 0 (iff (mem 0 39) (conj (mem 0 D) mask)))) :=
    h.inst D (by decide)
  exact (Alpha.convert z (q := ex B defining) (by decide +kernel)).proof

private def pack : Tree (imp (entry 16 47) (keepAt 16)) := by
  have e : Seq [entry 16 35] (entry 16 35) := Seq.top
  let u := Tree.generalize 35 (Seq.witness 35 e).intro.proof
  have h : Seq [] (imp (entry 16 47) (keepAt 16)) :=
    (Seq.mp.liftTree u).inst 47 (by decide)
  exact h.proof

private def coords : Tree (imp (op 16 35 35) (imp (op 16 47 48)
    (conj (eq 35 47) (eq 35 48)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 35 35) (imp (op 16 47 48)
      (conj (eq 35 47) (eq 35 48)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 35 (by decide)).inst
      35 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  exact h.proof

private def atPair : Seq ctx (iff (mem 16 B) (conj (mem 16 D) (keepAt 16))) :=
  (Seq.top : Seq ctx defining).inst 16 (by decide)

private def read : Seq (query B 47 48::ctx) (conj (mem 47 D) (eq 48 47)) := by
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 B) (op 16 47 48)
  let Γ := p::query B 47 48::ctx
  have w : Seq Γ p := Seq.top
  apply Seq.obtainEx (atPair.first.weak.weak.mp w.first).second _
    (fresh (by decide)) (by decide)
  have b : Seq (entry 16 35::Γ) (entry 16 35) := Seq.top
  have e := ((Seq.mp.liftTree coords).mp b.second).mp w.second.weak
  exact Seq.pair (eqMove e.first b.first (by decide)) (eqMove e.second e.first (by decide))

private def diagonal : Seq (mem 47 D::ctx) (query B 47 47) := by
  let Γ := mem 47 D::ctx
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak
  have t : Seq Γ (query D 47 47) :=
    ((h.inst 47 (by decide)).inst 47 (by decide)).mp (Seq.pair Seq.top Seq.top)
  apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
  let p := conj (mem 16 D) (op 16 47 47)
  have z : Seq (p::Γ) p := Seq.top
  have w := (Seq.mp.liftTree pack).mp (Seq.pair Seq.top.weak z.second)
  exact Seq.witness 16 (Seq.pair (atPair.second.weak.weak.mp
    (Seq.pair z.first w)) z.second)

def idLaw (w : Nat) := all 15 (all 16 (iff (cell w) (conj (mem 15 D) (eq 16 15))))
def exactGraph (w : Nat) := conj (clean w) (idLaw w)

private def raw : Seq ctx (idLaw B) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have a : Seq ctx (iff (query B 47 48) (edge B 47 48)) :=
    (((Seq.mp.liftTree u).inst B (by decide)).inst 47 (by decide)).inst 48 (by decide)
  let p := conj (mem 47 D) (eq 48 47)
  have r : Seq (p::ctx) p := Seq.top
  have z : Seq (p::ctx) (query B 47 48) :=
    back (p := query B 47 48) r.second (diagonal.intro.weak.mp r.first) (by decide)
  have b : Seq ctx (iff (edge B 47 48) p) := Seq.pair
    (Seq.intro (read.intro.weak.mp (a.second.weak.mp Seq.top)))
    (Seq.intro (a.first.weak.mp z))
  have c := Seq.gen 47 (Seq.gen 48 b (fresh (by decide))) (fresh (by decide))
  have d : Seq ctx (iff (cell B) (conj (mem 15 D) (eq 16 15))) :=
    (c.inst 15 (by decide)).inst 16 (by decide)
  exact Seq.gen 15 (Seq.gen 16 d (fresh (by decide))) (fresh (by decide))

private def included : Tree (imp cut.defining (imp (cell T) (cell B))) := by
  let Γ := [cell T,cut.defining]
  have d : Seq Γ cut.defining := Seq.top.weak
  have c : Seq Γ (iff (mem 7 T) (conj (mem 7 B) (Height.keep 7))) :=
    d.inst 7 (by decide)
  have r : Seq Γ (cell B) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (mem 7 T) (Height.pairAt 7)
    have a : Seq (p::Γ) p := Seq.top
    exact Seq.witness 7 (Seq.pair (c.first.weak.mp a.first).first a.second)
  exact r.intro.intro.proof

private def tidy : Seq [cut.defining,idLaw B] (exactGraph T) := by
  let Γ := [cut.defining,idLaw B]
  have h : Seq Γ cut.defining := Seq.top
  have b : Seq Γ (idLaw B) := Seq.top.weak
  have t := (Seq.mp.liftTree Height.proper.intro.proof).mp h
  have u := (Seq.mp.liftTree included).mp h
  have v := (Seq.mp.liftTree Height.visible.intro.proof).mp h
  let p := conj (mem 15 D) (eq 16 15)
  have r : Seq (p::Γ) p := Seq.top
  have w : Seq (p::Γ) (mem 16 D) := back (p := mem 16 D) r.second r.first rfl
  have m := (v.spec.spec.weak.mp (Seq.pair r.first w)).second.mp
    (b.spec.spec.second.weak.mp r)
  have a : Seq Γ (iff (cell T) p) := Seq.pair
    (Seq.intro (b.spec.spec.first.weak.mp (u.weak.mp Seq.top))) m.intro
  exact Seq.pair t (Seq.gen 15 (Seq.gen 16 a (fresh (by decide))) (fresh (by decide)))

private def build : Seq ctx (ex F (exactGraph F)) := by
  apply Seq.obtainEx (separationAt cut) _ (fresh (by decide)) (by decide)
  have h : Seq (cut.defining::ctx) cut.defining := Seq.top
  have r := ((Seq.mp.liftTree tidy.intro.intro.proof).mp raw.weak).mp h
  let n := all F (neg (exactGraph F))
  have z : Seq (n::cut.defining::ctx) n := Seq.top
  exact Seq.deny r.weak (z.inst T (by decide))

def construct : Tree (imp (LevelQuery.cells D) (ex F (exactGraph F))) := by
  have h : Seq [LevelQuery.cells D] (ex F (exactGraph F)) :=
    Seq.obtainEx (Seq.mp.liftTree separate) build (fresh (by decide)) (by decide)
  exact h.intro.proof

def map : Tree (imp (idLaw F) TraceExistence.idMap) := by
  let Γ := [mem 15 D,idLaw F]
  have h : Seq Γ (idLaw F) := Seq.top.weak
  have e : Seq Γ (iff (edge F 15 18) (conj (mem 15 D) (eq 18 15))) :=
    h.spec.inst 18 (by decide)
  have d : Seq Γ (iff (edge F 15 18) (eq 18 15)) := Seq.pair
    (Seq.intro (e.first.weak.mp Seq.top).second)
    (Seq.intro (e.second.weak.mp (Seq.pair Seq.top.weak Seq.top)))
  have r := Seq.gen 18 d (fresh (by decide))
  exact (Seq.gen 15 r.intro (fresh (by decide))).intro.proof

def admitsIdentity := all F (imp (exactGraph F) (mem F pool))

def unit : Tree (imp (LevelQuery.cells D) (imp law
    (imp admitsIdentity TraceExistence.unitResult))) := by
  let Γ := [admitsIdentity,law,LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak
  have l : Seq Γ law := Seq.top.weak
  have u : Seq Γ admitsIdentity := Seq.top
  have d : Seq Γ TraceExistence.unitResult := by
    apply Seq.obtainEx ((Seq.mp.liftTree construct).mp h) _
      (fresh (by decide +kernel)) (by decide)
    have a : Seq (exactGraph F::Γ) (exactGraph F) := Seq.top
    have k := (Seq.mp.liftTree map).mp a.second
    exact ((((Seq.mp.liftTree TraceExistence.unit).mp h.weak).mp l.weak).mp
      (u.spec.weak.mp a)).mp k
  exact d.intro.intro.intro.proof

def generatorTrace (w : Nat) := conj (clean w) (describes D w 5)
def generatorResult := ex g (conj (elt g) (generatorTrace g))

def generator : Tree (imp (LevelQuery.cells D) (imp law
    (imp (mem 5 pool) generatorResult))) := by
  let Γ := [mem 5 pool,law,LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak
  have l : Seq Γ law := Seq.top.weak
  have p : Seq Γ (mem 5 pool) := Seq.top
  let a := Tree.generalize F TraceExistence.derive
  have v : Seq Γ (ex T (generatorTrace T)) :=
    ((Seq.mp.liftTree a).inst 5 (by decide +kernel)).mp h
  have d : Seq Γ generatorResult := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq (generatorTrace T::Γ) (generatorTrace T) := Seq.top
    have r : Seq (generatorTrace T::Γ) (TraceCarrier.represented T) := by
      let n := all F (neg (TraceCarrier.witness T F))
      have z : Seq (n::generatorTrace T::Γ) n := Seq.top
      exact Seq.deny (Seq.pair p.weak t.second).weak (z.inst 5 (by decide))
    have b : Seq Γ (iff (elt T) (eligible T)) := l.inst T (by decide +kernel)
    have e := b.second.weak.mp (Seq.pair t.first r)
    let n := all g (neg (conj (elt g) (generatorTrace g)))
    have z : Seq (n::generatorTrace T::Γ) n := Seq.top
    exact Seq.deny (Seq.pair e t).weak (z.inst T (by decide +kernel))
  exact d.intro.intro.intro.proof

def result := ex I (ex g (conj (conj (elt I) (elt g))
  (conj TraceUnit.identity (generatorTrace g))))

def derive : Tree (imp (LevelQuery.cells D) (imp law (imp admitsIdentity
    (imp (mem 5 pool) result)))) := by
  let Γ := [mem 5 pool,admitsIdentity,law,LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak.weak.weak
  have l : Seq Γ law := Seq.top.weak.weak
  have a := (((Seq.mp.liftTree unit).mp h).mp l).mp Seq.top.weak
  have b := (((Seq.mp.liftTree generator).mp h).mp l).mp Seq.top
  have d : Seq Γ result := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (elt I) TraceUnit.identity
    let q := conj (elt g) (generatorTrace g)
    have x : Seq (q::p::Γ) p := Seq.top.weak
    have y : Seq (q::p::Γ) q := Seq.top
    exact Seq.witness I (Seq.witness g
      (Seq.pair (Seq.pair x.first y.first) (Seq.pair x.second y.second)))
  exact d.intro.intro.intro.intro.proof

def graphTape : Checked (imp (LevelQuery.cells D) (ex F (exactGraph F))) :=
  compile construct
def tape : Checked (imp (LevelQuery.cells D) (imp law (imp admitsIdentity
    (imp (mem 5 pool) result)))) := compile derive

#check graphTape
#print axioms graphTape
#check tape
#print axioms tape
end LTF.C.Hilbert.TraceIdentity
