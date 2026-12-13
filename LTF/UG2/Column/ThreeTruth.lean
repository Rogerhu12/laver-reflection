/- Adapted for the G14 column construction from LTF/UG3/ThreeTruth.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.C.MemberTest
import LTF.C.SyntaxTags
import LTF.U1.Rules

/-! The membership, negation, implication and quantifier constructors and the corresponding clauses of
    each of the two truth relations in the verifier's formula. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Ordered (op)
open SyntaxTags (label)
open AtomicClause (maps lang raw sat₀ sat₁ bundle agree num tested)
set_option maxRecDepth 8192

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def alpha {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 64 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 64 p q e)).mp h

def tag (k p a b : Nat) := ex 14 (conj (op 14 a b) (ex 15 (conj (label k) (op p 15 14))))

private def pairProof : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

def tagExists (k : Nat) : Tree (ex 52 (tag k 52 50 51)) := by
  have d : Seq [] (ex 30 (op 30 50 51)) :=
    (pairProof.inst 50 (by decide)).inst 51 (by decide)
  have e : Seq [] (ex 30 (op 30 15 14)) :=
    (pairProof.inst 15 (by decide)).inst 14 (by decide)
  have f : Seq [] (ex 14 (op 14 50 51)) := alpha d (by decide)
  have g : Seq [] (ex 52 (op 52 15 14)) := alpha e (by decide)
  have t : Seq [] (ex 15 (label k)) := ⟨SyntaxTags.labelExists k⟩
  have free : (label k).occurs 52 = false := by
    rw [label,OpenB.read,← occurs_toB,roundtrip]
    exact (B.ArithGraph.numeral k (15 : Fin 16)).bounded 52 (by decide)
  have z : Seq [] (ex 52 (tag k 52 50 51)) := by
    apply Seq.obtainEx f _ (fresh (by decide)) rfl
    apply Seq.obtainEx t.weak _ (fresh (by decide)) rfl
    apply Seq.obtainEx g.weak.weak _ (Fresh.cons (fresh (by decide)) free)
      (by simp [ex,occurs])
    exact Seq.witness 52 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact z.proof

def off (i s t : Nat) := all 70 (all 71
  (imp (conj (neg (eq 70 i)) (query s 70 71)) (query t 70 71)))
def switched (v i s t : Nat) := conj (maps t 6 v) (off i s t)
def each (v r s i a : Nat) := all 11 (imp (switched v i s 11) (query r a 11))
def reads (s i j : Nat) := ex 45 (ex 46 (conj (query s i 45)
  (conj (query s j 46) (mem 45 46))))
def need (k a b : Nat) := conj (mem 50 a) (conj (mem 51 b) (tag k 52 50 51))
def clause (k a b : Nat) (p : Formula) := all 50 (all 51 (all 52 (imp (need k a b) p)))
def formation := conj (clause 1 6 6 (mem 52 7))
  (conj (clause 3 7 7 (mem 52 7)) (clause 4 6 7 (mem 52 7)))
def rules (v r s : Nat) := conj (clause 1 6 6 (iff (query r 52 s) (reads s 50 51)))
  (conj (clause 3 7 7 (iff (query r 52 s) (imp (query r 50 s) (query r 51 s))))
    (clause 4 6 7 (iff (query r 52 s) (each v r s 50 51))))
def truth (v r : Nat) := all 10 (imp (maps 10 6 v) (rules v r 10))
def notCode := ex 15 (conj (label 2) (op 52 15 51))
def unary (p : Formula) := all 51 (all 52 (imp (conj (mem 51 7) notCode) p))
def negative (v r : Nat) := all 10 (imp (maps 10 6 v)
  (unary (iff (query r 52 10) (neg (query r 51 10)))))
def negation := conj (unary (mem 52 7)) (conj (negative 3 8) (negative 4 9))
def system := conj (conj formation negation) (conj (truth 3 8) (truth 4 9))
def natural := Statement.inductiveAtZero.change 0 6
def small := conj (maps 5 3 4) (all 6 (imp natural (ex 7 (ex 8 (ex 9 (conj system agree))))))

private def generation : Rule lang formation := by
  have h : Seq [lang] lang := Seq.top
  let a := all 50 (all 51 (all 52 (imp (conj (mem 50 6) (conj (mem 51 6)
    (imp (neg (tag 0 52 50 51)) (tag 1 52 50 51)))) (mem 52 7))))
  have d : Seq [lang] a := alpha h.first.first (by decide)
  have k : Seq [a] a := Seq.top
  have w : Seq [need 1 6 6,a] (need 1 6 6) := Seq.top
  have u := k.spec.spec.spec.weak.mp (Seq.pair w.first
    (Seq.pair w.second.first (Seq.intro w.second.second.weak)))
  have z := Seq.gen 50 (Seq.gen 51 (Seq.gen 52 u.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))
  have b : Seq [lang] (clause 3 7 7 (mem 52 7)) :=
    alpha h.first.second.second.first (by decide)
  have c : Seq [lang] (clause 4 6 7 (mem 52 7)) :=
    alpha h.first.second.second.second (by decide)
  exact (Seq.pair ((Seq.mp.liftTree z.intro.proof).mp d) (Seq.pair b c)).intro.proof

private def atom₀ : Rule sat₀ (imp (maps 10 6 3)
    (clause 1 6 6 (iff (query 8 52 10) (reads 10 50 51)))) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 1 6 6 (iff (query 8 52 10) (reads 10 50 51))) :=
    alpha t.second.first (by decide +kernel)
  exact d.intro.intro.proof

private def arrow₀ : Rule sat₀ (imp (maps 10 6 3)
    (clause 3 7 7 (iff (query 8 52 10) (imp (query 8 50 10) (query 8 51 10))))) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 3 7 7 (iff (query 8 52 10) (imp (query 8 50 10) (query 8 51 10)))) :=
    alpha t.second.second.second.first (by decide +kernel)
  exact d.intro.intro.proof

private def quant₀ : Rule sat₀ (imp (maps 10 6 3)
    (clause 4 6 7 (iff (query 8 52 10) (each 3 8 10 50 51)))) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 4 6 7 (iff (query 8 52 10) (each 3 8 10 50 51))) :=
    alpha t.second.second.second.second (by decide +kernel)
  exact d.intro.intro.proof

private def truth₀ : Rule sat₀ (truth 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have x := ((Seq.mp.liftTree atom₀).mp h).mp m
  have y := ((Seq.mp.liftTree arrow₀).mp h).mp m
  have z := ((Seq.mp.liftTree quant₀).mp h).mp m
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 (Seq.pair x (Seq.pair y z)).intro fr).intro.proof

private def atom₁ : Rule sat₁ (imp (maps 10 6 4)
    (clause 1 6 6 (iff (query 9 52 10) (reads 10 50 51)))) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 1 6 6 (iff (query 9 52 10) (reads 10 50 51))) :=
    alpha t.second.first (by decide +kernel)
  exact d.intro.intro.proof

private def arrow₁ : Rule sat₁ (imp (maps 10 6 4)
    (clause 3 7 7 (iff (query 9 52 10) (imp (query 9 50 10) (query 9 51 10))))) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 3 7 7 (iff (query 9 52 10) (imp (query 9 50 10) (query 9 51 10)))) :=
    alpha t.second.second.second.first (by decide +kernel)
  exact d.intro.intro.proof

private def quant₁ : Rule sat₁ (imp (maps 10 6 4)
    (clause 4 6 7 (iff (query 9 52 10) (each 4 9 10 50 51)))) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 4 6 7 (iff (query 9 52 10) (each 4 9 10 50 51))) :=
    alpha t.second.second.second.second (by decide +kernel)
  exact d.intro.intro.proof

private def truth₁ : Rule sat₁ (truth 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have x := ((Seq.mp.liftTree atom₁).mp h).mp m
  have y := ((Seq.mp.liftTree arrow₁).mp h).mp m
  have z := ((Seq.mp.liftTree quant₁).mp h).mp m
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 (Seq.pair x (Seq.pair y z)).intro fr).intro.proof

private def neg₀ : Rule sat₀ (negative 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    alpha m (by decide)
  have t := h.second.spec.mp a
  have d : Seq Γ (unary (iff (query 8 52 10) (neg (query 8 51 10)))) :=
    alpha t.second.second.first (by decide)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

private def neg₁ : Rule sat₁ (negative 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    alpha m (by decide)
  have t := h.second.spec.mp a
  have d : Seq Γ (unary (iff (query 9 52 10) (neg (query 9 51 10)))) :=
    alpha t.second.second.first (by decide)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

def expose : Rule bundle (conj system agree) := by
  have h : Seq [bundle] bundle := Seq.top
  have a := (Seq.mp.liftTree generation).mp h.first
  have b := (Seq.mp.liftTree truth₀).mp h.second.first
  have c := (Seq.mp.liftTree truth₁).mp h.second.second.first
  have d := (Seq.mp.liftTree (Alpha.sound 64 raw agree (by decide))).mp h.second.second.second
  have n : Seq [bundle] (unary (mem 52 7)) := alpha h.first.first.second.first (by decide)
  have u := (Seq.mp.liftTree neg₀).mp h.second.first
  have v := (Seq.mp.liftTree neg₁).mp h.second.second.first
  have w := Seq.pair n (Seq.pair u v)
  exact (Seq.pair (Seq.pair (Seq.pair a w) (Seq.pair b c)) d).intro.proof

def exposeAll : Rule OpenB.elementary small := by
  have h : Seq [OpenB.elementary] OpenB.elementary := Seq.top
  have m := ((Seq.mp.liftTree AtomicClause.derive).mp h).first
  have u : Seq [OpenB.elementary] tested := h.second
  have l := Stage.liftEx 7 (Stage.liftEx 8 (Stage.liftEx 9 expose))
  have n : Rule natural num := Alpha.sound 56 _ _ (by decide)
  have fr : Fresh 6 [OpenB.elementary] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [OpenB.elementary,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded 6 (by decide)
  have d : Seq [natural,OpenB.elementary] natural := Seq.top
  have q := (Seq.mp.liftTree l).mp (u.spec.weak.mp ((Seq.mp.liftTree n).mp d))
  exact (Seq.pair m (Seq.gen 6 q.intro fr)).intro.proof

end LTF.UG2.Column.Three
