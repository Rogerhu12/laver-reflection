import LTF.C.Quantified

/-! The implication constructor and its Tarski clauses on both sides. -/
namespace LTF.C.Hilbert.C2.Connective
open Formula Ordered EntryCanon OpenB AtomicClause LTF
open SyntaxTags (label)
set_option maxRecDepth 8192

def impCode := ex 14 (conj (op 14 31 32) (ex 15 (conj (label 3) (op 33 15 14))))
def ig := conj (mem 31 7) (conj (mem 32 7) impCode)
def formed := all 31 (all 32 (all 33 (imp ig (mem 33 7))))
def implication (s r : Nat) := all 31 (all 32 (all 33 (imp ig
  (iff (query r 33 s) (imp (query r 31 s) (query r 32 s))))))
def clauses (v r : Nat) := all 10 (imp (maps 10 6 v) (implication 10 r))
def laws := conj formed (conj (clauses 3 8) (clauses 4 9))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def bodyPair : Seq [] (ex 14 (op 14 31 32)) := Alpha.convert pairs.spec.spec (by decide)

private def allPair : Seq [] (ex 33 (op 33 15 14)) := by
  have d : Seq [] (ex 30 (op 30 15 14)) :=
    (pairs.inst 15 (by decide)).inst 14 (by decide)
  exact Alpha.convert d (by decide)

def impExists : Tree (ex 33 impCode) := by
  have t : Seq [] (ex 15 (label 3)) := ⟨SyntaxTags.labelExists 3⟩
  have d : Seq [] (ex 33 impCode) := by
    apply Seq.obtainEx bodyPair _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx allPair.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact d.proof

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 60 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 60 p q e)).mp h

def grammar : Tree (imp lang formed) := by
  have h : Seq [lang] lang := Seq.top
  have d : Seq [lang] formed := convert h.first.second.second.first (by decide +kernel)
  exact d.intro.proof

def source : Tree (imp sat₀ (clauses 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have q : Seq Γ (implication 10 8) := convert t.second.second.second.first (by decide +kernel)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 q.intro fr).intro.proof

def target : Tree (imp sat₁ (clauses 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have q : Seq Γ (implication 10 9) := convert t.second.second.second.first (by decide +kernel)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 q.intro fr).intro.proof

def derive : Tree (imp bundle laws) := by
  have h : Seq [bundle] bundle := Seq.top
  have f := (Seq.mp.liftTree grammar).mp h.first
  have s := (Seq.mp.liftTree source).mp h.second.first
  have t := (Seq.mp.liftTree target).mp h.second.second.first
  exact (Seq.pair f (Seq.pair s t)).intro.proof

#print axioms impExists
#print axioms derive
end LTF.C.Hilbert.C2.Connective
