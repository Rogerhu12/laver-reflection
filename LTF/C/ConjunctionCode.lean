import LTF.C.Quantified

/-! Build a conjunction code as the negation of an implication.
Read this same code on every assignment in each of B's two truth
relations. The arity, both subformulas and both truth sets are internal. -/
namespace LTF.C.Hilbert.ConjunctionCode
open Formula Ordered EntryCanon OpenB AtomicClause Quantified LTF
open SyntaxTags (label negCode)
set_option maxRecDepth 8192

def arrCode := ex 14 (conj (op 14 30 32) (ex 15 (conj (label 3) (op 33 15 14))))
def ig := conj (mem 30 7) (conj (mem 32 7) arrCode)
def lastCode := (negCode.change 31 33).change 32 34
def lastGuard := conj (mem 33 7) lastCode
def formation := all 30 (all 32 (all 33 (imp ig (mem 33 7))))
def arrRule (r : Nat) := all 30 (all 32 (all 33 (imp ig
  (iff (query r 33 10) (imp (query r 30 10) (query r 32 10))))))
def clauseAt (v r : Nat) := all 10 (imp (maps 10 6 v) (arrRule r))
def lawsAt (v r : Nat) := conj (clauses v r) (clauseAt v r)
def rules := conj (conj nForms formation) (conj (lawsAt 3 8) (lawsAt 4 9))

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 60 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 60 p q e)).mp h

def buildImp : Tree (ex 33 arrCode) := by
  have pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
    ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩
  have p : Seq [] (all 31 (all 32 (ex 14 (op 14 31 32)))) :=
    Alpha.convert pairs (by decide)
  have b : Seq [] (ex 14 (op 14 30 32)) := (p.inst 30 (by decide)).spec
  have d : Seq [] (ex 30 (op 30 15 14)) :=
    (pairs.inst 15 (by decide)).inst 14 (by decide)
  have q : Seq [] (ex 33 (op 33 15 14)) := Alpha.convert d (by decide)
  have t : Seq [] (ex 15 (label 3)) := ⟨SyntaxTags.labelExists 3⟩
  have u : Seq [] (ex 33 arrCode) := by
    apply Seq.obtainEx b _ (fr (by decide)) (by decide)
    apply Seq.obtainEx t.weak _ (fr (by decide)) (by decide)
    apply Seq.obtainEx q.weak.weak _ (fr (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
      (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
  exact u.proof

private def grammar : Tree (imp lang formation) := by
  have h : Seq [lang] lang := Seq.top
  have a : Seq [lang] formation := convert h.first.second.second.first (by decide +kernel)
  exact a.intro.proof

private def source : Tree (imp sat₀ (clauseAt 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have u : Seq Γ (arrRule 8) := convert t.second.second.second.first (by decide +kernel)
  have z : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 u.intro z).intro.proof

private def target : Tree (imp sat₁ (clauseAt 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have u : Seq Γ (arrRule 9) := convert t.second.second.second.first (by decide +kernel)
  have z : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 u.intro z).intro.proof

def extract : Tree (imp bundle rules) := by
  have h : Seq [bundle] bundle := Seq.top
  have a := (Seq.mp.liftTree Quantified.derive).mp h
  have f := (Seq.mp.liftTree grammar).mp h.first
  have s := (Seq.mp.liftTree source).mp h.second.first
  have t := (Seq.mp.liftTree target).mp h.second.second.first
  exact (Seq.pair (Seq.pair a.first.first f)
    (Seq.pair (Seq.pair a.second.first s) (Seq.pair a.second.second t))).intro.proof

private def logic {Γ : List Formula} {a b x y z : Formula}
    (n : Seq Γ (iff x (neg b))) (i : Seq Γ (iff y (imp a x)))
    (u : Seq Γ (iff z (neg y))) : Seq Γ (iff z (conj a b)) := by
  apply Seq.pair
  · apply Seq.intro
    have d := u.first.weak.mp Seq.top
    apply Seq.deny _ d.weak
    apply Seq.mp i.second.weak.weak
    apply Seq.intro
    have w : Seq (a::imp a (neg b)::z::Γ) (imp a (neg b)) := Seq.top.weak
    exact n.second.weak.weak.weak.mp (w.mp Seq.top)
  · apply Seq.intro
    have h : Seq (conj a b::Γ) (conj a b) := Seq.top
    apply Seq.mp u.second.weak
    apply Seq.deny h.second.weak
    exact n.first.weak.weak.mp ((i.first.weak.weak.mp Seq.top).mp h.first.weak)

def guard := conj ng (conj ig lastGuard)
def valueAt (v r : Nat) := all 10 (imp (maps 10 6 v)
  (iff (query r 34 10) (conj (query r 30 10) (query r 31 10))))
def test (v r : Nat) := imp (lawsAt v r) (imp guard (valueAt v r))

def evaluate : Tree (all 50 (all 51 (test 50 51))) := by
  let Γ := [maps 10 6 50,guard,lawsAt 50 51]
  have u : Seq Γ (lawsAt 50 51) := Seq.top.weak.weak
  have g : Seq Γ guard := Seq.top.weak
  have v := (u.first.spec.mp Seq.top).first
  have n := v.spec.spec.mp g.first
  have i := (u.second.spec.mp Seq.top).spec.spec.spec.mp g.second.first
  have q : Seq Γ (imp lastGuard (iff (query 51 34 10) (neg (query 51 33 10)))) :=
    (v.inst 33 (by decide)).inst 34 (by decide)
  have t := Seq.gen 10 (logic n i (q.mp g.second.second)).intro (fr (by decide))
  exact Tree.generalize 50 (Tree.generalize 51 t.intro.intro.intro.proof)

def ready := conj (mem 30 7) (mem 31 7)
def conclusion := conj (mem 34 7) (conj (valueAt 3 8) (valueAt 4 9))
def result := ex 32 (ex 33 (ex 34 (conj guard conclusion)))
private def ctx := [lastCode,arrCode,negCode,ready,rules]

private def assemble : Seq ctx result := by
  have r : Seq ctx rules := Seq.top.weak.weak.weak.weak
  have a : Seq ctx ready := Seq.top.weak.weak.weak
  have g : Seq ctx ng := Seq.pair a.second Seq.top.weak.weak
  have h : Seq ctx ig :=
    Seq.pair a.first (Seq.pair (r.first.first.spec.spec.mp g) Seq.top.weak)
  have k : Seq ctx lastGuard := Seq.pair (r.first.second.spec.spec.spec.mp h) Seq.top
  have t : Seq ctx guard := Seq.pair g (Seq.pair h k)
  have e : Seq ctx (imp lastGuard (mem 34 7)) :=
    (r.first.first.inst 33 (by decide)).inst 34 (by decide)
  have x : Seq ctx (test 3 8) :=
    ((Seq.mp.liftTree evaluate).inst 3 (by decide +kernel)).inst 8 (by decide +kernel)
  have y : Seq ctx (test 4 9) :=
    ((Seq.mp.liftTree evaluate).inst 4 (by decide +kernel)).inst 9 (by decide +kernel)
  have d : Seq ctx conclusion := Seq.pair (e.mp k)
    (Seq.pair ((x.mp r.second.first).mp t) ((y.mp r.second.second).mp t))
  exact Seq.witness 32 (Seq.witness 33 (Seq.witness 34 (Seq.pair t d)))

def realize : Tree (imp rules (imp ready result)) := by
  have last : Seq [] (ex 34 lastCode) := by
    have s : Seq [] (ex 32 (negCode.change 31 33)) :=
      (Seq.mp.liftTree (Tree.generalize 31 SyntaxTags.negExists)).inst 33 (by decide)
    exact Alpha.convert s (by decide +kernel)
  have r : Seq [ready,rules] result := by
    apply Seq.obtainEx (Seq.mp.liftTree SyntaxTags.negExists) _ (fr (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree buildImp) _ (fr (by decide)) (by decide)
    exact Seq.obtainEx last.weak.weak.weak.weak assemble (fr (by decide)) (by decide)
  exact r.intro.intro.proof

def derive : Tree (imp bundle (imp ready result)) := by
  have h : Seq [bundle] bundle := Seq.top
  exact ((Seq.mp.liftTree realize).mp ((Seq.mp.liftTree extract).mp h)).intro.proof

def tape : Checked (imp bundle (imp ready result)) := compile derive
#check tape
#print axioms tape
end LTF.C.Hilbert.ConjunctionCode
