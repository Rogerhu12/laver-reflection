import LTF.C.ConjunctionCode

/-! Common codes for a membership atom and for a path of two membership
edges. The same internal language and truth graphs are used throughout. -/
namespace LTF.C.Hilbert.GapAtoms
open Formula EntryCanon Ordered OpenB LTF
open AtomicClause (maps bundle lang sat₀ sat₁ generated clause rule secondTag)
set_option maxRecDepth 8192

def atom (i j s : Nat) := ex 45 (ex 46
  (conj (query s i 45) (conj (query s j 46) (mem 45 46))))
def readAtom (v r c i j : Nat) := all 10 (imp (maps 10 6 v)
  (iff (query r c 10) (atom i j 10)))
def code (i j c : Nat) := conj (mem c 7)
  (conj (readAtom 3 8 c i j) (readAtom 4 9 c i j))

def slots := conj (mem 20 6) (conj (mem 21 6) (mem 22 6))
def path (s : Nat) := conj (atom 20 22 s) (atom 22 21 s)
def test (v r c : Nat) := all 10 (imp (maps 10 6 v) (iff (query r c 10) (path 10)))
def body (c : Nat) := conj (mem c 7) (conj (test 3 8 c) (test 4 9 c))
def result := ex 31 (body 31)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 56 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 56 p q e)).mp h

/- The arity has already been chosen. Extract the atomic rules from
the given bundle without choosing any new truth graphs. -/
private def syntaxRule : Tree (imp lang generated) := by
  have h : Seq [lang] lang := Seq.top
  have d : Seq [lang] generated := convert h.first.first (by decide +kernel)
  exact d.intro.proof

private def source : Tree (imp sat₀ (clause 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have d : Seq Γ (rule 10 8) := convert (h.second.spec.mp a).second.first (by decide +kernel)
  have f : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro f).intro.proof

private def target : Tree (imp sat₁ (clause 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have d : Seq Γ (rule 10 9) := convert (h.second.spec.mp a).second.first (by decide +kernel)
  have f : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide)
  exact (Seq.gen 10 d.intro f).intro.proof

private def rules := conj generated (conj (clause 3 8) (clause 4 9))
private def extract : Tree (imp bundle rules) := by
  have h : Seq [bundle] bundle := Seq.top
  have a := (Seq.mp.liftTree syntaxRule).mp h.first
  have b := (Seq.mp.liftTree source).mp h.second.first
  have c := (Seq.mp.liftTree target).mp h.second.second.first
  exact (Seq.pair a (Seq.pair b c)).intro.proof

/-- Pair the two arbitrary indices and then pair their ordered pair with
the ordinal one. There is no distinctness requirement on the indices. -/
def tag : Tree (ex 22 secondTag) := by
  have pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
    ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩
  have a : Seq [] (ex 30 (op 30 20 21)) :=
    (pairs.inst 20 (by decide)).inst 21 (by decide)
  have b : Seq [] (ex 13 (op 13 20 21)) := Alpha.convert a (by decide)
  have d : Seq [] (ex 30 (op 30 14 13)) :=
    (pairs.inst 14 (by decide)).inst 13 (by decide)
  have e : Seq [] (ex 22 (op 22 14 13)) := Alpha.convert d (by decide)
  have t : Seq [] (ex 15 (SyntaxTags.label 1)) := ⟨SyntaxTags.labelExists 1⟩
  have u : Seq [] (ex 14 (neg (all 0 (imp (vacuous 0) (neg (succAt 0 14)))))) :=
    Alpha.convert t (by decide +kernel)
  have p : Seq [] (ex 22 secondTag) := by
    apply Seq.obtainEx b _ (fr (by decide)) (by decide)
    apply Seq.obtainEx u.weak _ (fr (by decide)) (by decide)
    apply Seq.obtainEx e.weak.weak _ (fr (by decide)) (by decide)
    exact Seq.witness 22 (Seq.witness 13 (Seq.pair Seq.top.weak.weak
      (Seq.witness 14 (Seq.pair Seq.top.weak Seq.top))))
  exact p.proof

private def atCode {v r : Nat} {Γ : List Formula}
    (c : Seq Γ (clause v r)) (g : Seq Γ AtomicClause.guard) (f : Fresh 10 Γ) :
    Seq Γ (readAtom v r 22 20 21) := by
  apply Seq.gen 10 _ f
  exact Seq.intro ((c.spec.weak.mp Seq.top).spec.spec.spec.mp g.weak)

private def realize : Tree (imp rules (imp Coordinate.index (ex 22 (code 20 21 22)))) := by
  let Γ := [Coordinate.index,rules]
  have r : Seq Γ rules := Seq.top.weak
  have i : Seq Γ Coordinate.index := Seq.top
  have d : Seq Γ (ex 22 (code 20 21 22)) := by
    apply Seq.obtainEx (Seq.mp.liftTree tag) _ (fr (by decide +kernel)) (by decide)
    have g : Seq (secondTag::Γ) AtomicClause.guard := Seq.pair i.first.weak (Seq.pair i.second.weak Seq.top)
    have u : Seq (secondTag::Γ) (imp (neg AtomicClause.firstTag) secondTag) :=
      g.second.second.weak.intro
    have m := r.first.spec.spec.spec.weak.mp
      (Seq.pair g.first (Seq.pair g.second.first u))
    have f : Fresh 10 (secondTag::Γ) := fr (by decide +kernel)
    have a := atCode r.second.first.weak g f
    have b := atCode r.second.second.weak g f
    exact Seq.witness 22 (Seq.pair m (Seq.pair a b))
  exact d.intro.intro.proof

private def single := imp Coordinate.index (ex 31 (code 20 21 31))
private def atoms : Tree (imp rules (all 20 (all 21 single))) := by
  have h : Seq [rules] rules := Seq.top
  have u : Seq [rules] single := (Seq.mp.liftTree (Alpha.sound 3
    (imp Coordinate.index (ex 22 (code 20 21 22))) single (by decide +kernel))).mp
      ((Seq.mp.liftTree realize).mp h)
  have v := Seq.gen 21 u (fr (by decide +kernel))
  exact (Seq.gen 20 v (fr (by decide +kernel))).intro.proof

def atomExists : Tree (imp bundle (imp Coordinate.index (ex 31 (code 20 21 31)))) := by
  have h : Seq [bundle] bundle := Seq.top
  have r := (Seq.mp.liftTree extract).mp h
  exact ((Seq.mp.liftTree atoms).mp r).spec.spec.intro.proof

private def left := code 20 22 30
private def right := code 22 21 31
private def premises := conj (all 20 (all 21 single)) ConjunctionCode.rules
private def pairCtx := [slots,premises]

private def twoAtoms : Seq pairCtx (conj (ex 30 left) (ex 31 right)) := by
  have h : Seq pairCtx premises := Seq.top.weak
  have t : Seq pairCtx slots := Seq.top
  have u : Seq pairCtx (imp (conj (mem 20 6) (mem 22 6)) (ex 31 (code 20 22 31))) :=
    h.first.spec.inst 22 (by decide +kernel)
  have v : Seq pairCtx (imp (conj (mem 22 6) (mem 21 6)) (ex 31 right)) :=
    (h.first.inst 22 (by decide +kernel)).spec
  have w := u.mp (Seq.pair t.first t.second.second)
  have a := (Seq.mp.liftTree (Alpha.sound 2 (ex 31 (code 20 22 31))
    (ex 30 left) (by decide +kernel))).mp w
  exact Seq.pair a (v.mp (Seq.pair t.second.second t.second.first))

private def keep : Tree (imp ConjunctionCode.result (ex 34 ConjunctionCode.conclusion)) := by
  have h : Seq [ConjunctionCode.result] (ex 34 ConjunctionCode.conclusion) := by
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
    exact Seq.witness 34 Seq.top.second
  exact h.intro.proof

private def logic {Γ : List Formula} {a b p q r : Formula}
    (x : Seq Γ (iff a p)) (y : Seq Γ (iff b q)) (z : Seq Γ (iff r (conj a b))) :
    Seq Γ (iff r (conj p q)) := by
  apply Seq.pair
  · have d : Seq (r::Γ) (conj a b) := z.first.weak.mp Seq.top
    exact Seq.intro (Seq.pair (x.first.weak.mp d.first) (y.first.weak.mp d.second))
  · have d : Seq (conj p q::Γ) (conj p q) := Seq.top
    exact Seq.intro (z.second.weak.mp
      (Seq.pair (x.second.weak.mp d.first) (y.second.weak.mp d.second)))

private def compose {Γ : List Formula} {v r : Nat}
    (a : Seq Γ (readAtom v r 30 20 22)) (b : Seq Γ (readAtom v r 31 22 21))
    (c : Seq Γ (ConjunctionCode.valueAt v r)) (f : Fresh 10 Γ) : Seq Γ (test v r 34) := by
  apply Seq.gen 10 _ f
  exact Seq.intro (logic (a.spec.weak.mp Seq.top) (b.spec.weak.mp Seq.top)
    (c.spec.weak.mp Seq.top))

private def joinCtx := [right,left,ConjunctionCode.rules]
private def joinCode : Seq joinCtx (ex 34 (body 34)) := by
  have l : Seq joinCtx left := Seq.top.weak
  have r : Seq joinCtx right := Seq.top
  have k : Seq joinCtx ConjunctionCode.rules := Seq.top.weak.weak
  have x := ((Seq.mp.liftTree ConjunctionCode.realize).mp k).mp (Seq.pair l.first r.first)
  have t := (Seq.mp.liftTree keep).mp x
  apply Seq.obtainEx t _ (fr (by decide +kernel)) (by decide)
  have h : Seq (ConjunctionCode.conclusion::joinCtx) ConjunctionCode.conclusion := Seq.top
  have f : Fresh 10 (ConjunctionCode.conclusion::joinCtx) := fr (by decide +kernel)
  have a := compose l.second.first.weak r.second.first.weak h.second.first f
  have b := compose l.second.second.weak r.second.second.weak h.second.second f
  exact Seq.witness 34 (Seq.pair h.first (Seq.pair a b))

private def build : Tree (imp premises (imp slots (ex 34 (body 34)))) := by
  have h : Seq pairCtx premises := Seq.top.weak
  have w : Seq pairCtx (imp left (imp right (ex 34 (body 34)))) :=
    (Seq.mp.liftTree joinCode.intro.intro.intro.proof).mp h.second
  have d : Seq pairCtx (ex 34 (body 34)) := by
    apply Seq.obtainEx twoAtoms.first _ (fr (by decide +kernel)) (by decide)
    apply Seq.obtainEx twoAtoms.second.weak _ (fr (by decide +kernel)) (by decide)
    exact (w.weak.weak.mp Seq.top.weak).mp Seq.top
  exact d.intro.intro.proof

/-- The code in slot 31 tests whether coordinate 20 is a member of
coordinate 22 and coordinate 22 is a member of coordinate 21. -/
def derive : Tree (imp bundle (imp slots result)) := by
  have h : Seq [slots,bundle] bundle := Seq.top.weak
  have p := (Seq.mp.liftTree atoms).mp ((Seq.mp.liftTree extract).mp h)
  have q := (Seq.mp.liftTree ConjunctionCode.extract).mp h
  have t := ((Seq.mp.liftTree build).mp (Seq.pair p q)).mp Seq.top
  have d := (Seq.mp.liftTree (Alpha.sound 2 (ex 34 (body 34)) result (by decide +kernel))).mp t
  exact d.intro.intro.proof

def tape : Checked (imp bundle (imp slots result)) := compile derive

#check atomExists
#print axioms atomExists
#check tape
#print axioms tape
end LTF.C.Hilbert.GapAtoms
