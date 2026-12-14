import LTF.UG3.Compile

/-! Obtain the equality and formation laws, together with the other
    constructors, from the actual verification language. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (lang sat₀ sat₁ bundle maps agree)
open Three (alpha tag fresh clause need)
open EntryCanon (query)
set_option maxRecDepth 8192

private def equalityLicense : Rule lang (license 0 6 6) := by
  have h : Seq [lang] lang := Seq.top
  let a := all 50 (all 51 (all 52 (imp (conj (mem 50 6) (conj (mem 51 6)
    (imp (neg (tag 0 52 50 51)) (tag 1 52 50 51)))) (mem 52 7))))
  have d : Seq [lang] a := alpha h.first.first (by decide)
  have k : Seq [a] a := Seq.top
  have w : Seq [need 0 6 6,a] (need 0 6 6) := Seq.top
  have t : Seq [need 0 6 6,a] (imp (neg (tag 0 52 50 51)) (tag 1 52 50 51)) :=
    Seq.intro (Seq.boom w.second.second.weak Seq.top)
  have u := k.spec.spec.spec.weak.mp (Seq.pair w.first (Seq.pair w.second.first t))
  have z := Seq.gen 50 (Seq.gen 51 (Seq.gen 52 u.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))
  exact ((Seq.mp.liftTree z.intro.proof).mp d).intro.proof

def equalReads (s i j : Nat) := ex 45 (ex 46 (conj (query s i 45)
  (conj (query s j 46) (eq 45 46))))
def eqnRule (v r : Nat) := all 10 (imp (maps 10 6 v)
  (clause 0 6 6 (iff (query r 52 10) (equalReads 10 50 51))))

private def eqn0 : Rule sat₀ (eqnRule 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 0 6 6 (iff (query 8 52 10) (equalReads 10 50 51))) :=
    alpha t.first (by decide +kernel)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

private def eqn1 : Rule sat₁ (eqnRule 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    alpha m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (clause 0 6 6 (iff (query 9 52 10) (equalReads 10 50 51))) :=
    alpha t.first (by decide +kernel)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro fr).intro.proof

def table (v r : Nat) := conj (eqnRule v r) (conj (Three.truth v r) (Three.negative v r))
def syntaxLaws := conj (license 0 6 6) (conj Three.formation unaryLicense)
def full := conj syntaxLaws (conj (table 3 8) (conj (table 4 9) agree))

def data : Rule bundle full := by
  have h : Seq [bundle] bundle := Seq.top
  have w := (Seq.mp.liftTree Three.expose).mp h
  have k := w.first.first.second
  have a := (Seq.mp.liftTree equalityLicense).mp h.first
  have b := (Seq.mp.liftTree eqn0).mp h.second.first
  have c := (Seq.mp.liftTree eqn1).mp h.second.second.first
  have d := Seq.pair a (Seq.pair w.first.first.first k.first)
  have l := Seq.pair b (Seq.pair w.first.second.first k.second.first)
  have r := Seq.pair c (Seq.pair w.first.second.second k.second.second)
  exact (Seq.pair d (Seq.pair l (Seq.pair r w.second))).intro.proof

def makeIndices {Γ : List Formula} {n : Nat}
    (slots : ∀ i, i < n → Seq Γ (mem (Slots.name i) 6)) (d : Seq Γ syntaxLaws) :
    Indices Γ n :=
  ⟨slots,d.first,d.second.first.first,d.second.first.second.first,
    d.second.first.second.second,d.second.second⟩

end LTF.UG3.Arity
