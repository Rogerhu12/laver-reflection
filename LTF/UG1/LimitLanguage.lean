import LTF.UG1.LimitSlots

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps bundle lang sat₀ sat₁)
open Ordered (op)
open SyntaxTags (label)

abbrev Op := Nat → Nat → Nat → Formula
def atom (a b : Nat) : Op := fun _ _ s =>
  ex 45 (ex 46 (conj (query s a 45) (conj (query s b 46) (mem 45 46))))
def arr (a b : Nat) : Op := fun _ t s => imp (query t a s) (query t b s)
def notAt (a : Nat) : Op := fun _ t s => neg (query t a s)
def off (i s u : Nat) := all 36 (all 37
  (imp (conj (neg (eq 36 i)) (query s 36 37)) (query u 36 37)))
def updated (i s u v : Nat) := conj (maps u 6 v) (off i s u)
def univ (i a : Nat) : Op := fun v t s =>
  all 40 (imp (updated i s 40 v) (query t a 40))
def eqn (p : Nat) (op : Op) (v t s : Nat) := iff (query t p s) (op v t s)
def law (v t p : Nat) (op : Op) :=
  all 10 (imp (maps 10 6 v) (eqn p op v t 10))
def node (p : Nat) (op : Op) := conj (mem p 7)
  (conj (law 3 8 p op) (law 4 9 p op))

private def binary (n : Nat) := ex 14 (conj (op 14 51 52)
  (ex 15 (conj (label n) (op 53 15 14))))
private def unary := ex 15 (conj (label 2) (op 53 15 51))

private def pair (a b p : Nat) := ex p (op p a b)
private def allPairs := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)

private def makeBinary (n : Nat) (small : n = 1 ∨ n = 3 ∨ n = 4) : Tree (ex 53 (binary n)) := by
  have a : Seq [] (pair 51 52 14) :=
    fastRename (((Seq.mp.liftTree allPairs).inst 51 (by decide +kernel)).inst 52 (by decide +kernel)) (by decide +kernel)
  have b : Seq [] (pair 15 14 53) :=
    fastRename (((Seq.mp.liftTree allPairs).inst 15 (by decide +kernel)).inst 14 (by decide +kernel)) (by decide +kernel)
  have z : Seq [] (ex 53 (binary n)) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by rcases small with rfl|rfl|rfl <;> decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree (SyntaxTags.labelExists n)) _ (fresh (by decide +kernel))
      (by rcases small with rfl|rfl|rfl <;> decide +kernel)
    apply Seq.obtainEx b.weak.weak _ (fresh (by rcases small with rfl|rfl|rfl <;> decide +kernel))
      (by rcases small with rfl|rfl|rfl <;> decide +kernel)
    exact Seq.witness 53 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact z.proof

private def makeUnary : Tree (ex 53 unary) := by
  have a : Seq [] (pair 15 51 53) :=
    fastRename (((Seq.mp.liftTree allPairs).inst 15 (by decide +kernel)).inst 51 (by decide +kernel)) (by decide +kernel)
  have u : Seq [] (ex 53 unary) := by
    apply Seq.obtainEx (Seq.mp.liftTree (SyntaxTags.labelExists 2)) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 53 (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))
  exact u.proof

private def guardA := conj (mem 51 6) (conj (mem 52 6) (binary 1))
private def ruleA (p : Formula) := all 51 (all 52 (all 53 (imp guardA p)))
def makeA := all 51 (all 52 (imp (conj (mem 51 6) (mem 52 6)) (ex 53 (node 53 (atom 51 52)))))
private def guardI := conj (mem 51 7) (conj (mem 52 7) (binary 3))
private def ruleI (p : Formula) := all 51 (all 52 (all 53 (imp guardI p)))
def makeI := all 51 (all 52 (imp (conj (mem 51 7) (mem 52 7)) (ex 53 (node 53 (arr 51 52)))))
private def guardN := conj (mem 51 7) unary
private def ruleN (p : Formula) := all 51 (all 53 (imp guardN p))
def makeN := all 51 (imp (mem 51 7) (ex 53 (node 53 (notAt 51))))
private def guardQ := conj (mem 51 6) (conj (mem 52 7) (binary 4))
private def ruleQ (p : Formula) := all 51 (all 52 (all 53 (imp guardQ p)))
def makeQ := all 51 (all 52 (imp (conj (mem 51 6) (mem 52 7)) (ex 53 (node 53 (univ 51 52)))))

private def formed :=
  conj (ruleA (mem 53 7)) (conj (ruleI (mem 53 7))
    (conj (ruleN (mem 53 7)) (ruleQ (mem 53 7))))
private def atRow (v t : Nat) :=
  conj (ruleA (eqn 53 (atom 51 52) v t 10)) (conj (ruleI (eqn 53 (arr 51 52) v t 10))
    (conj (ruleN (eqn 53 (notAt 51) v t 10)) (ruleQ (eqn 53 (univ 51 52) v t 10))))
private def rows (v t : Nat) := all 10 (imp (maps 10 6 v) (atRow v t))
private def tests := conj formed (conj (rows 3 8) (rows 4 9))

private def grammar : Rule lang formed := by
  have h : Seq [lang] lang := Seq.top
  let raw := all 51 (all 52 (all 53 (imp (conj (mem 51 6) (conj (mem 52 6)
    (imp (neg (binary 0)) (binary 1)))) (mem 53 7))))
  have r : Seq [lang] raw := fastRename h.first.first (by decide +kernel)
  have a : Seq [lang] (ruleA (mem 53 7)) := by
    apply Seq.gen 51 _ (fresh (by decide +kernel))
    apply Seq.gen 52 _ (fresh (by decide +kernel))
    apply Seq.gen 53 _ (fresh (by decide +kernel))
    apply Seq.intro
    have y : Seq [guardA,lang] guardA := Seq.top
    exact r.spec.spec.spec.weak.mp
      (Seq.pair y.first (Seq.pair y.second.first (Seq.intro y.second.second.weak)))
  have i : Seq [lang] (ruleI (mem 53 7)) :=
    fastRename h.first.second.second.first (by decide +kernel)
  have n : Seq [lang] (ruleN (mem 53 7)) :=
    fastRename h.first.second.first (by decide +kernel)
  have q : Seq [lang] (ruleQ (mem 53 7)) :=
    fastRename h.first.second.second.second (by decide +kernel)
  exact (Seq.pair a (Seq.pair i (Seq.pair n q))).intro.proof

private def rows3 : Rule sat₀ (rows 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have s : Seq Γ (maps 10 6 3) := Seq.top
  have u : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    fastRename s (by decide +kernel)
  have m := h.second.spec.mp u
  have a : Seq Γ (ruleA (eqn 53 (atom 51 52) 3 8 10)) :=
    fastRename m.second.first (by decide +kernel)
  have i : Seq Γ (ruleI (eqn 53 (arr 51 52) 3 8 10)) :=
    fastRename m.second.second.second.first (by decide +kernel)
  have n : Seq Γ (ruleN (eqn 53 (notAt 51) 3 8 10)) :=
    fastRename m.second.second.first (by decide +kernel)
  have q : Seq Γ (ruleQ (eqn 53 (univ 51 52) 3 8 10)) :=
    fastRename m.second.second.second.second (by decide +kernel)
  have t := Seq.pair a (Seq.pair i (Seq.pair n q))
  exact (Seq.gen 10 t.intro (fresh (by decide +kernel))).intro.proof

private def rows4 : Rule sat₁ (rows 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have s : Seq Γ (maps 10 6 4) := Seq.top
  have u : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    fastRename s (by decide +kernel)
  have m := h.second.spec.mp u
  have a : Seq Γ (ruleA (eqn 53 (atom 51 52) 4 9 10)) :=
    fastRename m.second.first (by decide +kernel)
  have i : Seq Γ (ruleI (eqn 53 (arr 51 52) 4 9 10)) :=
    fastRename m.second.second.second.first (by decide +kernel)
  have n : Seq Γ (ruleN (eqn 53 (notAt 51) 4 9 10)) :=
    fastRename m.second.second.first (by decide +kernel)
  have q : Seq Γ (ruleQ (eqn 53 (univ 51 52) 4 9 10)) :=
    fastRename m.second.second.second.second (by decide +kernel)
  have t := Seq.pair a (Seq.pair i (Seq.pair n q))
  exact (Seq.gen 10 t.intro (fresh (by decide +kernel))).intro.proof

private def project : Rule bundle tests := by
  have h : Seq [bundle] bundle := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree grammar).mp h.first)
    (Seq.pair ((Seq.mp.liftTree rows3).mp h.second.first)
      ((Seq.mp.liftTree rows4).mp h.second.second.first))).intro.proof

private def buildA : Rule tests makeA := by
  let Γ := [binary 1,conj (mem 51 6) (mem 52 6),tests]
  have h : Seq Γ tests := Seq.top.weak.weak
  have p : Seq Γ (conj (mem 51 6) (mem 52 6)) := Seq.top.weak
  have g : Seq Γ guardA := Seq.pair p.first (Seq.pair p.second Seq.top)
  have m := h.first.first.spec.spec.spec.mp g
  have a : Seq Γ (law 3 8 53 (atom 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.first.spec.weak.mp Seq.top).first.spec.spec.spec.mp g.weak)
  have b : Seq Γ (law 4 9 53 (atom 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.second.spec.weak.mp Seq.top).first.spec.spec.spec.mp g.weak)
  have v : Seq [conj (mem 51 6) (mem 52 6),tests] (ex 53 (node 53 (atom 51 52))) :=
    Seq.obtainEx (Seq.mp.liftTree (makeBinary 1 (by decide +kernel)))
      (Seq.witness 53 (Seq.pair m (Seq.pair a b))) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 51 (Seq.gen 52 v.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

private def buildI : Rule tests makeI := by
  let Γ := [binary 3,conj (mem 51 7) (mem 52 7),tests]
  have h : Seq Γ tests := Seq.top.weak.weak
  have p : Seq Γ (conj (mem 51 7) (mem 52 7)) := Seq.top.weak
  have g : Seq Γ guardI := Seq.pair p.first (Seq.pair p.second Seq.top)
  have m := h.first.second.first.spec.spec.spec.mp g
  have a : Seq Γ (law 3 8 53 (arr 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.first.spec.weak.mp Seq.top).second.first.spec.spec.spec.mp g.weak)
  have b : Seq Γ (law 4 9 53 (arr 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.second.spec.weak.mp Seq.top).second.first.spec.spec.spec.mp g.weak)
  have v : Seq [conj (mem 51 7) (mem 52 7),tests] (ex 53 (node 53 (arr 51 52))) :=
    Seq.obtainEx (Seq.mp.liftTree (makeBinary 3 (by decide +kernel)))
      (Seq.witness 53 (Seq.pair m (Seq.pair a b))) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 51 (Seq.gen 52 v.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

private def buildN : Rule tests makeN := by
  let Γ := [unary,mem 51 7,tests]
  have h : Seq Γ tests := Seq.top.weak.weak
  have p : Seq Γ (mem 51 7) := Seq.top.weak
  have g : Seq Γ guardN := Seq.pair p Seq.top
  have m := h.first.second.second.first.spec.spec.mp g
  have a : Seq Γ (law 3 8 53 (notAt 51)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.first.spec.weak.mp Seq.top).second.second.first.spec.spec.mp g.weak)
  have b : Seq Γ (law 4 9 53 (notAt 51)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.second.spec.weak.mp Seq.top).second.second.first.spec.spec.mp g.weak)
  have v : Seq [mem 51 7,tests] (ex 53 (node 53 (notAt 51))) :=
    Seq.obtainEx (Seq.mp.liftTree makeUnary)
      (Seq.witness 53 (Seq.pair m (Seq.pair a b))) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 51 v.intro
    (fresh (by decide +kernel))).intro.proof

private def buildQ : Rule tests makeQ := by
  let Γ := [binary 4,conj (mem 51 6) (mem 52 7),tests]
  have h : Seq Γ tests := Seq.top.weak.weak
  have p : Seq Γ (conj (mem 51 6) (mem 52 7)) := Seq.top.weak
  have g : Seq Γ guardQ := Seq.pair p.first (Seq.pair p.second Seq.top)
  have m := h.first.second.second.second.spec.spec.spec.mp g
  have a : Seq Γ (law 3 8 53 (univ 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.first.spec.weak.mp Seq.top).second.second.second.spec.spec.spec.mp g.weak)
  have b : Seq Γ (law 4 9 53 (univ 51 52)) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.intro ((h.second.second.spec.weak.mp Seq.top).second.second.second.spec.spec.spec.mp g.weak)
  have v : Seq [conj (mem 51 6) (mem 52 7),tests] (ex 53 (node 53 (univ 51 52))) :=
    Seq.obtainEx (Seq.mp.liftTree (makeBinary 4 (by decide +kernel)))
      (Seq.witness 53 (Seq.pair m (Seq.pair a b))) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 51 (Seq.gen 52 v.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

def constructors := conj makeA (conj makeI (conj makeN makeQ))
def language : Rule bundle constructors :=
  U1.cut project (U1.both buildA (U1.both buildI (U1.both buildN buildQ)))

end LTF.UG1.Limit
