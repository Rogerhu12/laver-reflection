import LTF.UG4.Shape

/-! The arity, formula set and truth graphs remain internal sets.
Project all five Tarski constructors, including the implication tag
and equality tag needed for singleton tests. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)
open EntryCanon (query)
open AtomicClause (maps lang)
open Ordered (op)
open SyntaxTags (negCode allCode)
set_option maxRecDepth 8192

def binary (k l r c : Nat) := ex 14 (conj (op 14 l r)
  (ex 15 (conj (SyntaxTags.label k) (op c 15 14))))
def tag (k : Nat) := binary k 30 32 33

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def bodyPair : Seq [] (ex 14 (op 14 30 32)) := by
  have d : Seq [] (all 31 (all 32 (ex 14 (op 14 31 32)))) := Alpha.convert pairs (by decide)
  exact (d.inst 30 (by decide)).spec

private def codePair : Seq [] (ex 33 (op 33 15 14)) := by
  have d : Seq [] (ex 30 (op 30 15 14)) :=
    (pairs.inst 15 (by decide)).inst 14 (by decide)
  exact Alpha.convert d (by decide)

private theorem freeLabel (k j : Nat) (h : j ≠ 15) :
    (SyntaxTags.label k).occurs j = false := by
  change (fromB (LTF.B.nm k 15)).occurs j = false
  rw [← occurs_toB,roundtrip]
  exact LTF.B.nm_free k 15 j h

def code (k : Nat) : Tree (ex 33 (tag k)) := by
  have t : Seq [] (ex 15 (SyntaxTags.label k)) := ⟨SyntaxTags.labelExists k⟩
  have d : Seq [] (ex 33 (tag k)) := by
    apply Seq.obtainEx bodyPair _ (clearSlots (by decide)) _
    · apply Seq.obtainEx t.weak _ (clearSlots (by decide)) _
      · apply Seq.obtainEx codePair.weak.weak _
          ((clearSlots (n := 33) (Γ := [op 14 30 32]) (by decide)).cons
            (freeLabel k 33 (by decide))) (by simp [ex,occurs])
        exact Seq.witness 33 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
          (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
      · simp [tag,binary,ex,conj,occurs,show (op 14 30 32).occurs 15 = false from by decide]
    · simp [tag,binary,ex,occurs]
  exact d.proof

def vars := conj (mem 30 6) (mem 32 6)
def arg (k : Nat) := conj (mem 30 6) (conj (mem 32 6) (tag k))
def input := conj (mem 30 7) (conj (mem 32 7) (tag 3))
def formation := all 30 (all 32 (all 33 (imp (conj (mem 30 6)
  (conj (mem 32 6) (imp (neg (tag 0)) (tag 1)))) (mem 33 7))))
def implication := all 30 (all 32 (all 33 (imp input (mem 33 7))))
def syntaxData := conj formation (conj implication Quantified.formed)

def grammar : Rule lang syntaxData := by
  have h : Seq [lang] lang := Seq.top
  have a : Seq [lang] formation :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp h.first.first
  have b : Seq [lang] implication :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp h.first.second.second.first
  exact (Seq.pair a (Seq.pair b ((Seq.mp.liftTree Quantified.grammar).mp h))).intro.proof

def atom (rel : Nat → Nat → Formula) (s : Nat) := ex 45 (ex 46
  (conj (query s 30 45) (conj (query s 32 46) (rel 45 46))))
def atomLaw (k : Nat) (rel : Nat → Nat → Formula) (s r : Nat) :=
  all 30 (all 32 (all 33 (imp (arg k) (iff (query r 33 s) (atom rel s)))))
def impLaw (s r : Nat) := all 30 (all 32 (all 33 (imp input
  (iff (query r 33 s) (imp (query r 30 s) (query r 32 s))))))
def lawsAt (s v r : Nat) := conj (atomLaw 0 eq s r) (conj (atomLaw 1 mem s r)
  (conj (Quantified.negation s r) (conj (impLaw s r) (Quantified.quantifier s v r))))
def laws (v r : Nat) := all 10 (imp (maps 10 6 v) (lawsAt 10 v r))

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 64 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 64 p q e)).mp h

def atSource : Rule AtomicClause.sat₀ (laws 3 8) := by
  let Γ := [maps 10 6 3,AtomicClause.sat₀]
  have b : Seq Γ AtomicClause.sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (LTF.B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have z := b.second.spec.mp a
  have e : Seq Γ (atomLaw 0 eq 10 8) := convert z.first (by decide +kernel)
  have t : Seq Γ (atomLaw 1 mem 10 8) := convert z.second.first (by decide +kernel)
  have i : Seq Γ (impLaw 10 8) := convert z.second.second.second.first (by decide +kernel)
  have u := ((Seq.mp.liftTree Quantified.source).mp b).spec.mp m
  have d : Seq Γ (lawsAt 10 3 8) :=
    Seq.pair e (Seq.pair t (Seq.pair u.first (Seq.pair i u.second)))
  have fr : Fresh 10 [AtomicClause.sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [AtomicClause.sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (LTF.B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

def atTarget : Rule AtomicClause.sat₁ (laws 4 9) := by
  let Γ := [maps 10 6 4,AtomicClause.sat₁]
  have b : Seq Γ AtomicClause.sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (LTF.B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have z := b.second.spec.mp a
  have e : Seq Γ (atomLaw 0 eq 10 9) := convert z.first (by decide +kernel)
  have t : Seq Γ (atomLaw 1 mem 10 9) := convert z.second.first (by decide +kernel)
  have i : Seq Γ (impLaw 10 9) := convert z.second.second.second.first (by decide +kernel)
  have u := ((Seq.mp.liftTree Quantified.target).mp b).spec.mp m
  have d : Seq Γ (lawsAt 10 4 9) :=
    Seq.pair e (Seq.pair t (Seq.pair u.first (Seq.pair i u.second)))
  have fr : Fresh 10 [AtomicClause.sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [AtomicClause.sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (LTF.B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

def basis := conj triple syntaxData
def model (v r : Nat) := conj (Endpoint.trans v) (laws v r)
def tests := conj basis (conj (model 3 8) (conj (model 4 9) (conj source target)))

def project : Rule data tests := by
  have h : Seq [data] data := Seq.top
  have a := h.second.second.second.second
  have b : Seq [data] basis := Seq.pair h.second.first ((Seq.mp.liftTree grammar).mp a.first)
  have s := Seq.pair h.first.first ((Seq.mp.liftTree atSource).mp a.second.first)
  have t := Seq.pair h.first.second ((Seq.mp.liftTree atTarget).mp a.second.second)
  exact (Seq.pair b (Seq.pair s (Seq.pair t
    (Seq.pair h.second.second.first h.second.second.second.first)))).intro.proof

#check code
#print axioms code
#check project
#print axioms project

end LTF.UG4.Transfer.Syntax
