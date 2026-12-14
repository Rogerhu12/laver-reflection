import LTF.UG1.FixedTuple
import LTF.U1.Adjunction

/-! The three names are the members of the successor of the internal two.
The three values are installed by successive updates, retaining all
entries at earlier names by the off-coordinate clauses. -/
namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)

set_option maxRecDepth 8192

namespace Triple

private def addTwo := Junk.add 23 23 6
private def twoData := conj (Statement.inductiveAtZero.change 0 23) SlotPair.two
private def ready := conj (Statement.inductiveAtZero.change 0 6) slots

private def successor : Rule addTwo (succAt 23 6) := by
  have t : Seq [addTwo] addTwo := Seq.top
  have v : Seq [addTwo] (conj (imp (mem 7 23) (mem 7 6))
      (imp (mem 7 6) (imp (neg (mem 7 23)) (eq 7 23)))) := t.second.inst 7 (by decide +kernel)
  have u : Seq [addTwo] (imp (imp (neg (mem 7 23)) (eq 7 23)) (mem 7 6)) := by
    let Γ := [neg (mem 7 6),imp (neg (mem 7 23)) (eq 7 23),addTwo]
    have n : Seq Γ (neg (mem 7 23)) := Seq.deny (v.first.weak.weak.weak.mp Seq.top) Seq.top.weak
    have e : Seq Γ (eq 7 23) := Seq.top.weak.mp n
    exact Seq.intro (Seq.raa t.first.weak.weak (eqMove e Seq.top (by decide +kernel)))
  exact (Seq.gen 7 (Seq.pair v.second u) (fresh (by decide +kernel))).intro.proof

private def members : Tree (imp twoData (imp addTwo ready)) := by
  let Γ := [addTwo,twoData]
  have h : Seq Γ addTwo := Seq.top
  have d : Seq Γ twoData := Seq.top.weak
  have a := d.second
  have t : Seq Γ (imp (Statement.inductiveAtZero.change 0 23)
      (all 5 (imp (succAt 23 5) (Statement.inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 23 (by decide +kernel)
  have k : Seq Γ (imp (succAt 23 6) (Statement.inductiveAtZero.change 0 6)) :=
    (t.mp d.first).inst 6 (by decide +kernel)
  have n := k.mp ((Seq.mp.liftTree successor).mp h)
  have u : Seq Γ (mem 20 6) := (h.second.inst 20 (by decide +kernel)).first.mp a.first
  have v : Seq Γ (mem 21 6) := (h.second.inst 21 (by decide +kernel)).first.mp a.second.first
  have irr : Seq Γ (neg (mem 23 23)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 23 (by decide +kernel)
  have e : Seq Γ (neg (eq 20 23)) := by
    have z : Seq (eq 20 23::Γ) (eq 20 23) := Seq.top
    exact Seq.deny (eqMove z a.first.weak (by decide +kernel)) irr.weak
  have f : Seq Γ (neg (eq 21 23)) := by
    have z : Seq (eq 21 23::Γ) (eq 21 23) := Seq.top
    exact Seq.deny (eqMove z a.second.first.weak (by decide +kernel)) irr.weak
  have allThree : Seq Γ (all 24 (imp (mem 24 6)
      (imp (neg (eq 24 20)) (imp (neg (eq 24 21)) (eq 24 23))))) := by
    let Δ := neg (eq 24 21)::neg (eq 24 20)::mem 24 6::Γ
    have y : Seq Γ (iff (mem 24 23) (imp (neg (eq 24 20)) (eq 24 21))) :=
      a.second.second.second.inst 24 (by decide +kernel)
    have b : Seq Γ (imp (mem 24 6) (imp (neg (mem 24 23)) (eq 24 23))) :=
      (h.second.inst 24 (by decide +kernel)).second
    have s : Seq Δ (neg (mem 24 23)) :=
      Seq.deny ((y.first.weak.weak.weak.weak.mp Seq.top).mp Seq.top.weak.weak) Seq.top.weak
    have w : Seq Δ (eq 24 23) := (b.weak.weak.weak.mp Seq.top.weak.weak).mp s
    exact Seq.gen 24 w.intro.intro.intro (fresh (by decide +kernel))
  have p : Seq Γ slots := Seq.pair u (Seq.pair v (Seq.pair h.first
    (Seq.pair a.second.second.first (Seq.pair e (Seq.pair f allThree)))))
  exact (Seq.pair n p).intro.intro.proof

private def prepare : Rule SlotPair.data (ex 6 ready) := by
  have d : Seq [SlotPair.data] SlotPair.data := Seq.top
  have p : Seq [SlotPair.data] twoData := Seq.pair d.first d.second.first
  have a : Seq [SlotPair.data] (ex 65 (Junk.add 23 23 65)) :=
    ((Seq.mp.liftTree Junk.adjoin).inst 23 (by decide +kernel)).inst 23 (by decide +kernel)
  have b : Seq [SlotPair.data] (ex 6 addTwo) := fastRename a (by decide +kernel)
  have r : Seq [SlotPair.data] (ex 6 ready) := by
    apply Seq.obtainEx b _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 6 (((Seq.mp.liftTree members).mp p.weak).mp Seq.top)
  exact r.intro.proof

def names : Tree three := by
  have h : Seq [] (ex 20 (ex 21 (ex 23 (ex 22 SlotPair.data)))) := ⟨SlotPair.construct⟩
  have d : Seq [] three := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 20 (Seq.witness 21 (Seq.witness 23
      ((Seq.mp.liftTree prepare).mp Seq.top)))
  exact d.proof

private def put (s i u x : Nat) := conj (updated i s u 50) (query u i x)
private def values := vals 50 51 52 53
private def result := ex 54 (tuple 50 54 51 52 53)
private def one := put 55 20 56 51
private def two := put 56 21 57 52
private def threePut := put 57 23 54 53

private def combine : Tree (imp slots (imp one (imp two (imp threePut result)))) := by
  let Γ := [threePut,two,one,slots]
  have z : Seq Γ threePut := Seq.top
  have y : Seq Γ two := Seq.top.weak
  have x : Seq Γ one := Seq.top.weak.weak
  have s : Seq Γ slots := Seq.top.weak.weak.weak
  have n := s.second.second.second
  have a : Seq Γ (imp (conj (neg (eq 20 21)) (query 56 20 51)) (query 57 20 51)) :=
    (y.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b : Seq Γ (imp (conj (neg (eq 20 23)) (query 57 20 51)) (query 54 20 51)) :=
    (z.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have c : Seq Γ (imp (conj (neg (eq 21 23)) (query 57 21 52)) (query 54 21 52)) :=
    (z.first.second.inst 21 (by decide +kernel)).inst 52 (by decide +kernel)
  have u := b.mp (Seq.pair n.second.first (a.mp (Seq.pair n.first x.second)))
  have v := c.mp (Seq.pair n.second.second.first y.second)
  have d : Seq Γ result :=
    Seq.witness 54 (Seq.pair z.first.first (Seq.pair u (Seq.pair v z.second)))
  exact d.intro.intro.intro.intro.proof

private def firstPut : Tree (imp slots (imp values (imp (maps 55 6 50) (ex 56 one)))) := by
  let Γ := [maps 55 6 50,values,slots]
  have s : Seq Γ slots := Seq.top.weak.weak
  have v : Seq Γ values := Seq.top.weak
  have t : Seq Γ (imp (maps 55 6 50) (imp (mem 20 6) (imp (mem 51 50)
      (ex 40 (put 55 20 40 51))))) :=
    ((((Seq.mp.liftTree Fixed.writeProof).inst 55 (by decide +kernel)).inst 50 (by decide +kernel)).inst 20
      (by decide +kernel)).inst 51 (by decide +kernel)
  have r : Seq Γ (ex 56 one) := fastRename (((t.mp Seq.top).mp s.first).mp v.first) (by decide +kernel)
  exact r.intro.intro.intro.proof

private def secondPut : Tree (imp slots (imp values (imp one (ex 57 two)))) := by
  let Γ := [one,values,slots]
  have x : Seq Γ one := Seq.top
  have s : Seq Γ slots := Seq.top.weak.weak
  have v : Seq Γ values := Seq.top.weak
  have t : Seq Γ (imp (maps 56 6 50) (imp (mem 21 6) (imp (mem 52 50)
      (ex 40 (put 56 21 40 52))))) :=
    ((((Seq.mp.liftTree Fixed.writeProof).inst 56 (by decide +kernel)).inst 50 (by decide +kernel)).inst 21
      (by decide +kernel)).inst 52 (by decide +kernel)
  have r : Seq Γ (ex 57 two) := fastRename
    (((t.mp x.first.first).mp s.second.first).mp v.second.first) (by decide +kernel)
  exact r.intro.intro.intro.proof

private def thirdPut : Tree (imp slots (imp values (imp two (ex 54 threePut)))) := by
  let Γ := [two,values,slots]
  have x : Seq Γ two := Seq.top
  have s : Seq Γ slots := Seq.top.weak.weak
  have v : Seq Γ values := Seq.top.weak
  have t : Seq Γ (imp (maps 57 6 50) (imp (mem 23 6) (imp (mem 53 50)
      (ex 40 (put 57 23 40 53))))) :=
    ((((Seq.mp.liftTree Fixed.writeProof).inst 57 (by decide +kernel)).inst 50 (by decide +kernel)).inst 23
      (by decide +kernel)).inst 53 (by decide +kernel)
  have r : Seq Γ (ex 54 threePut) := fastRename
    (((t.mp x.first.first).mp s.second.second.first).mp v.second.second) (by decide +kernel)
  exact r.intro.intro.intro.proof

def assignments : Tree supplies := by
  let Γ := [values,slots]
  have s : Seq Γ slots := Seq.top.weak
  have v : Seq Γ values := Seq.top
  have t : Seq Γ (imp (mem 51 50) (ex 40 (maps 40 6 50))) :=
    ((Seq.mp.liftTree Fixed.fillProof).inst 50 (by decide +kernel)).inst 51 (by decide +kernel)
  have a : Seq Γ (ex 55 (maps 55 6 50)) := fastRename (t.mp v.first) (by decide +kernel)
  have b := ((Seq.mp.liftTree firstPut).mp s).mp v
  have c := ((Seq.mp.liftTree secondPut).mp s).mp v
  have d := ((Seq.mp.liftTree thirdPut).mp s).mp v
  have u := (Seq.mp.liftTree combine).mp s
  have h : Seq Γ result := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (b.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (c.weak.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (d.weak.weak.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact ((u.weak.weak.weak.weak.mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  exact h.intro.intro.proof

end Triple

def getThree : Tree three := Triple.names
def getSupply : Tree supplies := Triple.assignments

end LTF.UG1.Limit
