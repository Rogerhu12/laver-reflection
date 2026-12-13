import LTF.C.Coordinate
import LTF.C.Ordered
import LTF.Integration.FixedTape

/-! Project the membership clause from the actual two truth sets.
The variable numbers 6 to 11 here are the binders of the verifier's
elementarity formula. No correctness premise for an external evaluator
is used. -/
namespace LTF.C.Hilbert.AtomicClause
open Formula EntryCanon Ordered Coordinate OpenB LTF
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def maps (f d r : Nat) :=
  conj (conj (all 36 (imp (mem 36 f)
    (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38)))))) (total f d))
    (all 36 (all 37 (imp (query f 36 37) (mem 37 r))))

def firstTag := ex 13 (conj (op 13 20 21) (ex 14 (conj
  (vacuous 14) (op 22 14 13))))
def secondTag := ex 13 (conj (op 13 20 21) (ex 14 (conj
  (neg (all 0 (imp (vacuous 0) (neg (succAt 0 14))))) (op 22 14 13))))
def generated := all 20 (all 21 (all 22 (imp
  (conj (mem 20 6) (conj (mem 21 6) (imp (neg firstTag) secondTag)))
  (mem 22 7))))
def guard := conj (mem 20 6) (conj (mem 21 6) secondTag)
def rule (s t : Nat) := all 20 (all 21 (all 22 (imp guard
  (iff (query t 22 s) (value s)))))
def clause (v t : Nat) := all 10 (imp (maps 10 6 v) (rule 10 t))
def agreement := all 22 (imp (mem 22 7) (iff (query 8 22 10) (query 9 22 11)))
def comparison := conj (maps 11 6 4) (conj moves agreement)
def agree := all 10 (imp (maps 10 6 3) (ex 11 comparison))
def evidence := conj generated (conj (clause 3 8) (conj (clause 4 9) agree))
def finite := all 6 (imp (Statement.inductiveAtZero.change 0 6)
  (ex 7 (ex 8 (ex 9 evidence))))
def projected := conj (maps 5 3 4) finite

def lang := read (B.EmbeddingFormula.language (6 : Fin 10) 7)
def sat₀ := read (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8)
def sat₁ := read (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9)
def raw := read (B.EmbeddingFormula.agreement (5 : Fin 10) 6 3 4 7 8 9)
def bundle := conj lang (conj sat₀ (conj sat₁ raw))
def num := read (B.ArithGraph.natural (6 : Fin 7))
def tested := all 6 (imp num (ex 7 (ex 8 (ex 9 bundle))))

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 56 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 56 p q e)).mp h

private def formation : Tree (imp lang generated) := by
  have h : Seq [lang] lang := Seq.top
  have d : Seq [lang] generated :=
    convert h.first.first (by decide)
  exact d.intro.proof

private def src : Tree (imp sat₀ (clause 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide)
  have t := h.second.spec.mp a
  have d : Seq Γ (rule 10 8) :=
    convert t.second.first (by decide)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

private def dst : Tree (imp sat₁ (clause 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide)
  have t := h.second.spec.mp a
  have d : Seq Γ (rule 10 9) :=
    convert t.second.first (by decide)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

private def compare : Tree (imp raw agree) :=
  Alpha.sound 64 raw agree (by decide)

private def project : Tree (imp bundle evidence) := by
  have h : Seq [bundle] bundle := Seq.top
  have a := (Seq.mp.liftTree formation).mp h.first
  have b := (Seq.mp.liftTree src).mp h.second.first
  have c := (Seq.mp.liftTree dst).mp h.second.second.first
  have d := (Seq.mp.liftTree compare).mp h.second.second.second
  exact (Seq.pair a (Seq.pair b (Seq.pair c d))).intro.proof

def derive : Tree (imp elementary projected) := by
  have h : Seq [elementary] elementary := Seq.top
  have m : Seq [elementary] (maps 5 3 4) :=
    convert h.first (by decide)
  have u : Seq [elementary] tested := h.second
  have l := Stage.liftEx 7 (Stage.liftEx 8 (Stage.liftEx 9 project))
  have n : Tree (imp (Statement.inductiveAtZero.change 0 6) num) :=
    Alpha.sound 56 _ _ (by decide)
  have fr : Fresh 6 [elementary] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [elementary,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded 6 (by decide)
  have d : Seq [elementary] finite := by
    apply Seq.gen 6 _ fr
    apply Seq.intro
    exact (Seq.mp.liftTree l).mp (u.spec.weak.mp ((Seq.mp.liftTree n).mp Seq.top))
  exact (Seq.pair m d).intro.proof

theorem derivePrf :
    B.Prf .zf (code derive) (toB (imp elementary projected)).code = true := checked derive

end LTF.C.Hilbert.AtomicClause
