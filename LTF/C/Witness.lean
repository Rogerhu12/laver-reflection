import LTF.C.Quantified
import LTF.C.SyntaxTags

/-! Quantified reflection using B's language and both B truth graphs.
The matrix in slot 31 ranges over the entire internal language. -/
namespace LTF.C.Hilbert.WitnessTransfer
open Formula EntryCanon OpenB Quantified LTF
open AtomicClause (maps comparison bundle num)
open SyntaxTags (negCode allCode)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def body (s v r : Nat) := conj (update s v) (query r 31 40)
def existsAt (s v r : Nat) := ex 40 (body s v r)
def negative (s r : Nat) := neg (query r 33 s)
def evaluated (s v r : Nat) := iff (existsAt s v r) (negative s r)
def codeGuard := conj ng ag
def test (s v r : Nat) := imp (clauses v r) (imp (maps s 6 v)
  (imp codeGuard (evaluated s v r)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def ctx := [codeGuard,maps 52 6 50,clauses 50 51]

private def localNeg : Seq ctx (imp (maps 40 6 50)
    (iff (query 51 32 40) (neg (query 51 31 40)))) := by
  have h : Seq ctx (clauses 50 51) := Seq.top.weak.weak
  have n : Seq ctx (all 10 (imp (maps 10 6 50) (negation 10 51))) := by
    apply Seq.gen 10 _ (fresh (by decide))
    exact Seq.intro (h.spec.weak.mp Seq.top).first
  have m : Seq ctx (imp (maps 40 6 50) (negation 40 51)) := n.inst 40 (by decide)
  have g : Seq ctx codeGuard := Seq.top
  exact Seq.intro ((m.weak.mp Seq.top).spec.spec.mp g.first.weak)

private def localAll : Seq ctx (iff (query 51 33 52) (literal 52 50 51)) := by
  have h : Seq ctx (clauses 50 51) := Seq.top.weak.weak
  have k : Seq ctx (imp (maps 52 6 50) (conj (negation 52 51) (quantifier 52 50 51))) :=
    h.inst 52 (by decide)
  exact (k.mp Seq.top.weak).second.spec.spec.spec.mp Seq.top.second

private def forward : Seq ctx (imp (existsAt 52 50 51) (negative 52 51)) := by
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  let Γ := body 52 50 51 :: existsAt 52 50 51 :: ctx
  have d : Seq Γ (body 52 50 51) := Seq.top
  have n := (localNeg.weak.weak.mp d.first.first).first
  have v := localAll.first
  exact Seq.deny d.second.weak
    (n.weak.mp ((v.weak.weak.weak.mp Seq.top).spec.mp d.first.weak))

private def backward : Seq ctx (imp (negative 52 51) (existsAt 52 50 51)) := by
  let Γ := neg (existsAt 52 50 51) :: negative 52 51 :: ctx
  have h : Seq Γ (neg (existsAt 52 50 51)) := Seq.top
  have n : Seq Γ (literal 52 50 51) := by
    apply Seq.gen 40 _ (fresh (by decide))
    apply Seq.intro
    have d : Seq (update 52 50::Γ) (update 52 50) := Seq.top
    have u := (localNeg.weak.weak.weak.mp d.first).second
    exact u.mp (Seq.deny (Seq.witness 40 (Seq.pair d.weak Seq.top)) h.weak.weak)
  exact Seq.intro (Seq.raa (localAll.second.weak.weak.mp n) Seq.top.weak)

def evaluate : Tree (all 52 (all 50 (all 51 (test 52 50 51)))) :=
  .generalize 52 (.generalize 50 (.generalize 51
    (Seq.pair forward backward).intro.intro.intro.proof))

def guard := conj (mem 30 6) (mem 31 7)
def agreement := iff (existsAt 10 3 8) (existsAt 11 4 9)
def allFormulas := all 30 (all 31 (imp guard agreement))
def matchesAt := all 10 (imp (maps 10 6 3) (ex 11 (conj comparison allFormulas)))

private def chain {Γ : List Formula} {p q r : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

private def invert {Γ : List Formula} {p q : Formula} (a : Seq Γ (iff p q)) :
    Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (a.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (a.first.weak.weak.mp Seq.top) Seq.top.weak))

private def params := [guard,comparison,maps 10 6 3,laws]
private def work := allCode :: negCode :: params

private def onCode : Seq work agreement := by
  have a : Seq work allCode := Seq.top
  have n : Seq work negCode := Seq.top.weak
  have p : Seq work guard := Seq.top.weak.weak
  have t : Seq work comparison := Seq.top.weak.weak.weak
  have s : Seq work (maps 10 6 3) := Seq.top.weak.weak.weak.weak
  have h : Seq work laws := Seq.top.weak.weak.weak.weak.weak
  have m : Seq work ng := Seq.pair p.second n
  have u := h.first.first.spec.spec.mp m
  have q : Seq work ag := Seq.pair p.first (Seq.pair u a)
  have w := h.first.second.spec.spec.spec.mp q
  have k : Seq work (imp (mem 33 7) (iff (query 8 33 10) (query 9 33 11))) :=
    t.second.second.inst 33 (by decide)
  have l : Seq work (test 10 3 8) :=
    (((Seq.mp.liftTree evaluate).inst 10 (by decide)).inst 3 (by decide)).inst 8 (by decide)
  have r : Seq work (test 11 4 9) :=
    (((Seq.mp.liftTree evaluate).inst 11 (by decide)).inst 4 (by decide)).inst 9 (by decide)
  have v := ((l.mp h.second.first).mp s).mp (Seq.pair m q)
  have z := ((r.mp h.second.second).mp t.first).mp (Seq.pair m q)
  exact chain v (chain (invert (k.mp w)) (Seq.pair z.second z.first))

private def onFormula : Seq params agreement := by
  have n : Seq params (ex 32 negCode) := Seq.mp.liftTree SyntaxTags.negExists
  apply Seq.obtainEx n _ (fresh (by decide)) (by decide)
  have a : Seq (negCode::params) (ex 33 allCode) := Seq.mp.liftTree SyntaxTags.allExists
  exact Seq.obtainEx a onCode (fresh (by decide)) (by decide)

private def sameTuple :
    Seq [comparison,maps 10 6 3,laws] (ex 11 (conj comparison allFormulas)) := by
  have y := Seq.gen 31 onFormula.intro (fresh (by decide))
  exact Seq.witness 11 (Seq.pair Seq.top (Seq.gen 30 y (fresh (by decide))))

private def lift : Tree (imp laws (imp AtomicClause.agree matchesAt)) := by
  let Γ := [maps 10 6 3,AtomicClause.agree,laws]
  have a : Seq Γ AtomicClause.agree := Seq.top.weak
  have p : Seq Γ (ex 11 (conj comparison allFormulas)) := by
    apply Seq.obtainEx (a.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    have d : Seq (comparison::Γ) laws := Seq.top.weak.weak.weak
    have z := (Seq.mp.liftTree sameTuple.intro.intro.intro.proof).mp d
    exact (z.mp Seq.top.weak).mp Seq.top
  exact (Seq.gen 10 p.intro (fresh (by decide))).intro.intro.proof

def matrix := conj bundle matchesAt
def project : Tree (imp bundle matrix) := by
  have h : Seq [bundle] bundle := Seq.top
  have u := (Seq.mp.liftTree Quantified.derive).mp h
  have a := (Seq.mp.liftTree Quantified.agree).mp h
  exact (Seq.pair h (((Seq.mp.liftTree lift).mp u).mp a)).intro.proof

def allLengths := all 6 (imp num (ex 7 (ex 8 (ex 9 matrix))))

/-- Same syntax and truth sets, same transported tuple, arbitrary
internal slot and arbitrary internal formula in the language. -/
def derive : Tree (imp elementary allLengths) := by
  have h : Seq [elementary] elementary := Seq.top
  have d : Seq [elementary] AtomicClause.tested := h.second
  have p := Stage.liftEx 7 (Stage.liftEx 8 (Stage.liftEx 9 project))
  have f : Fresh 6 [elementary] := by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [elementary,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded 6 (by decide)
  exact (Seq.gen 6 (Seq.intro ((Seq.mp.liftTree p).mp (d.spec.weak.mp Seq.top))) f).intro.proof

def checkedTransfer : Checked (imp elementary allLengths) := compile derive
theorem derivePrf : B.Prf .zf (code derive) (toB (imp elementary allLengths)).code = true :=
  checked derive

#check derivePrf
#print axioms derivePrf
#check checkedTransfer
#print axioms checkedTransfer
end LTF.C.Hilbert.WitnessTransfer
