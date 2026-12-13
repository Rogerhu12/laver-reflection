import LTF.C.SyntaxTags

/-! Project the grammar, negation and universal quantifier tests from
the two actual Tarski relations. The length in slot 6 stays arbitrary. -/
namespace LTF.C.Hilbert.Quantified
open Formula Ordered EntryCanon OpenB AtomicClause LTF
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

open SyntaxTags (negCode allCode)
def ng := conj (mem 31 7) negCode
def ag := conj (mem 30 6) (conj (mem 32 7) allCode)
def nForms := all 31 (all 32 (imp ng (mem 32 7)))
def aForms := all 30 (all 32 (all 33 (imp ag (mem 33 7))))
def formed := conj nForms aForms
def off (s : Nat) := all 36 (all 37 (imp (conj (neg (eq 36 30)) (query s 36 37))
  (query 40 36 37)))
def update (s v : Nat) := conj (maps 40 6 v) (off s)
def negation (s r : Nat) := all 31 (all 32 (imp ng
  (iff (query r 32 s) (neg (query r 31 s)))))
def literal (s v r : Nat) := all 40 (imp (update s v) (query r 32 40))
def quantifier (s v r : Nat) := all 30 (all 32 (all 33 (imp ag
  (iff (query r 33 s) (literal s v r)))))
def clauses (v r : Nat) := all 10 (imp (maps 10 6 v)
  (conj (negation 10 r) (quantifier 10 v r)))
def laws := conj formed (conj (clauses 3 8) (clauses 4 9))

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 60 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 60 p q e)).mp h

def grammar : Tree (imp lang formed) := by
  have h : Seq [lang] lang := Seq.top
  have n : Seq [lang] nForms := convert h.first.second.first (by decide +kernel)
  have q : Seq [lang] aForms := convert h.first.second.second.second (by decide +kernel)
  exact (Seq.pair n q).intro.proof

def source : Tree (imp sat₀ (clauses 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have n : Seq Γ (negation 10 8) := convert t.second.second.first (by decide +kernel)
  have q : Seq Γ (quantifier 10 3 8) := convert t.second.second.second.second (by decide +kernel)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 (Seq.pair n q).intro fr).intro.proof

def target : Tree (imp sat₁ (clauses 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have n : Seq Γ (negation 10 9) := convert t.second.second.first (by decide +kernel)
  have q : Seq Γ (quantifier 10 4 9) := convert t.second.second.second.second (by decide +kernel)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 (Seq.pair n q).intro fr).intro.proof

def derive : Tree (imp bundle laws) := by
  have h : Seq [bundle] bundle := Seq.top
  have f := (Seq.mp.liftTree grammar).mp h.first
  have s := (Seq.mp.liftTree source).mp h.second.first
  have t := (Seq.mp.liftTree target).mp h.second.second.first
  exact (Seq.pair f (Seq.pair s t)).intro.proof

def agree : Tree (imp bundle AtomicClause.agree) := by
  have h : Seq [bundle] bundle := Seq.top
  have u := Alpha.sound 64 raw AtomicClause.agree (by decide +kernel)
  exact ((Seq.mp.liftTree u).mp h.second.second.second).intro.proof

end LTF.C.Hilbert.Quantified
