import LTF.C.LimitFormation

/-! Read the matrices at every assignment of either of the original
Tarski sets. Formula 66 is equivalent to absence of an update at 23
that satisfies the intermediate-point test. -/
namespace LTF.C.Hilbert.C2.LimitCodes
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (maps)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula} {p q r a b : Formula}

def chain (d : Seq Γ (iff p q)) (e : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (e.first.weak.mp (d.first.weak.mp Seq.top)))
    (Seq.intro (d.second.weak.mp (e.second.weak.mp Seq.top)))

def flip (d : Seq Γ (iff p q)) : Seq Γ (iff q p) := Seq.pair d.second d.first

def invert (d : Seq Γ (iff p q)) : Seq Γ (iff (neg p) (neg q)) :=
  Seq.pair (Seq.intro (Seq.deny (d.second.weak.weak.mp Seq.top) Seq.top.weak))
    (Seq.intro (Seq.deny (d.first.weak.weak.mp Seq.top) Seq.top.weak))

def combine (d : Seq Γ (iff p q)) (e : Seq Γ (iff a b)) : Seq Γ (iff (conj p a) (conj q b)) :=
  Seq.pair (Seq.intro (Seq.pair (d.first.weak.mp Seq.top.first) (e.first.weak.mp Seq.top.second)))
    (Seq.intro (Seq.pair (d.second.weak.mp Seq.top.first) (e.second.weak.mp Seq.top.second)))

private def decode {n j k : Formula} (u : Seq Γ (iff n (neg b)))
    (v : Seq Γ (iff j (imp a n))) (w : Seq Γ (iff k (neg j))) : Seq Γ (iff k (conj a b)) := by
  have f : Seq (imp a n::Γ) (imp a (neg b)) :=
    Seq.intro (u.first.weak.weak.mp (Seq.top.weak.mp Seq.top))
  have g : Seq (imp a (neg b)::Γ) (imp a n) :=
    Seq.intro (u.second.weak.weak.mp (Seq.top.weak.mp Seq.top))
  exact chain w (invert (chain v (Seq.pair f.intro g.intro)))

def value (s i j : Nat) := ex 45 (ex 46
  (conj (query s i 45) (conj (query s j 46) (mem 45 46))))
def update (k s v : Nat) := conj (maps 40 6 v)
  (all 36 (all 37 (imp (conj (neg (eq 36 k)) (query s 36 37)) (query 40 36 37))))
def witness (k s v t c : Nat) := ex 40 (conj (update k s v) (query t c 40))
def below (s r : Nat) := iff (query r 60 s) (value s 21 20)
def middle (s r : Nat) := iff (query r 65 s) (conj (value s 21 23) (value s 23 20))
def maximal (s v r : Nat) := iff (query r 69 s)
  (conj (query r 60 s) (neg (witness 23 s v r 65)))
def evaluations (v r : Nat) := all 10 (imp (maps 10 6 v)
  (conj (below 10 r) (conj (middle 10 r) (maximal 10 v r))))
def clauses (v r : Nat) := conj (AtomicClause.clause v r)
  (conj (Quantified.clauses v r) (Connective.clauses v r))

private def atoms := all 50 (all 51 (all 52 (imp (ag 50 51 52)
  (iff (query 8 52 10) (value 10 50 51)))))
private def earlier : Rule (AtomicClause.rule 10 8) atoms := Alpha.sound 4 _ _ (by decide +kernel)
private def ctx := [maps 10 6 3,guards,clauses 3 8]

private def binary : Seq ctx (conj (below 10 8) (middle 10 8)) := by
  have m : Seq ctx (maps 10 6 3) := Seq.top
  have g : Seq ctx guards := Seq.top.weak
  have f : Seq ctx (clauses 3 8) := Seq.top.weak.weak
  have a := (Seq.mp.liftTree earlier).mp (f.first.spec.mp m)
  have n := (f.second.first.spec.mp m).first
  have d := f.second.second.spec.mp m
  have x := (((a.inst 21 (by decide)).inst 20 (by decide)).inst 60 (by decide)).mp g.first
  have y := (((a.inst 21 (by decide)).inst 23 (by decide)).inst 61 (by decide)).mp g.second.first
  have z := (((a.inst 23 (by decide)).inst 20 (by decide)).inst 62 (by decide)).mp g.second.second.first
  have h := g.second.second.second
  have b := ((n.inst 62 (by decide)).inst 63 (by decide)).mp h.first
  have c := (((d.inst 61 (by decide)).inst 63 (by decide)).inst 64 (by decide)).mp h.second.first
  have e := ((n.inst 64 (by decide)).inst 65 (by decide)).mp h.second.second.first
  exact Seq.pair x (chain (decode b c e) (combine y z))

private def universal := all 40 (imp (update 23 10 3) (query 8 64 40))
private def atChange : Seq ctx (imp (update 23 10 3) (iff (query 8 65 40) (neg (query 8 64 40)))) := by
  have g : Seq ctx guards := Seq.top.weak
  have f : Seq ctx (clauses 3 8) := Seq.top.weak.weak
  have p : Seq [clauses 3 8] (clauses 3 8) := Seq.top
  have t : Seq [clauses 3 8] (all 10 (imp (maps 10 6 3) (Quantified.negation 10 8))) :=
    Seq.gen 10 (Seq.intro (p.second.first.spec.weak.mp Seq.top).first) (fresh (by decide +kernel))
  have d : Seq ctx (imp (maps 40 6 3) (Quantified.negation 40 8)) :=
    ((Seq.mp.liftTree t.intro.proof).mp f).inst 40 (by decide)
  have u : Seq (update 23 10 3::ctx) (update 23 10 3) := Seq.top
  have v := d.weak.mp u.first
  exact (((v.inst 64 (by decide)).inst 65 (by decide)).mp g.second.second.second.second.second.first.weak).intro

private def absence : Seq ctx (iff universal (neg (witness 23 10 3 8 65))) := by
  let e := witness 23 10 3 8 65
  let p := conj (update 23 10 3) (query 8 65 40)
  have a : Seq (universal::ctx) (neg e) := by
    have h : Seq (universal::ctx) universal := Seq.top
    have y : Seq (p::universal::ctx) p := Seq.top
    have b := Seq.deny (h.spec.weak.mp y.first)
      ((atChange.weak.weak.mp y.first).first.mp y.second)
    have k := Seq.gen 40 b (fresh (by decide +kernel))
    exact Seq.deny k.weak Seq.top
  have d : Seq (neg e::ctx) universal := by
    apply Seq.gen 40 _ (fresh (by decide +kernel))
    apply Seq.intro
    let Δ := update 23 10 3::neg e::ctx
    have x : Seq Δ (update 23 10 3) := Seq.top
    have h : Seq Δ (neg e) := Seq.top.weak
    have s := (atChange.weak.weak.mp x).second
    exact Seq.raa (Seq.witness 40 (Seq.pair x.weak (s.weak.mp Seq.top))) h.weak
  exact Seq.pair a.intro d.intro

private def last : Seq ctx (maximal 10 3 8) := by
  have m : Seq ctx (maps 10 6 3) := Seq.top
  have g : Seq ctx guards := Seq.top.weak
  have f : Seq ctx (clauses 3 8) := Seq.top.weak.weak
  have t := g.second.second.second.second.second.second
  have l := f.second.first.spec.mp m
  have d := f.second.second.spec.mp m
  have b : Seq ctx (iff (query 8 66 10) universal) :=
    (((l.second.inst 23 (by decide)).inst 64 (by decide)).inst 66 (by decide)).mp t.first
  have x := ((l.first.inst 66 (by decide)).inst 67 (by decide)).mp t.second.first
  have y := (((d.inst 60 (by decide)).inst 67 (by decide)).inst 68 (by decide)).mp t.second.second.first
  have z := ((l.first.inst 68 (by decide)).inst 69 (by decide)).mp t.second.second.second
  have eq := Seq.self (Γ:=ctx) (query 8 60 10)
  exact chain (decode x y z) (combine (Seq.pair eq eq) (chain b absence))

def truth : Rule (clauses 3 8) (imp guards (evaluations 3 8)) := by
  have d := Seq.pair binary.first (Seq.pair binary.second last)
  exact (Seq.gen 10 d.intro (fresh (by decide +kernel))).intro.intro.proof

def readBoth : Rule structureLaws (imp guards (conj (evaluations 3 8) (evaluations 4 9))) := by
  have h : Seq [guards,structureLaws] structureLaws := Seq.top.weak
  have l := Seq.pair h.first.second.first (Seq.pair h.second.first.second.first h.second.second.second.first)
  have r := Seq.pair h.first.second.second.first
    (Seq.pair h.second.first.second.second h.second.second.second.second)
  have d : Seq [guards,structureLaws] (imp (clauses 4 9) (imp guards (evaluations 4 9))) :=
    ((Seq.mp.liftTree (Tree.generalize 3 (Tree.generalize 8 truth))).inst 4 (by decide +kernel)).inst
      9 (by decide +kernel)
  exact (Seq.pair (((Seq.mp.liftTree truth).mp l).mp Seq.top) ((d.mp r).mp Seq.top)).intro.intro.proof

#print axioms readBoth
end LTF.C.Hilbert.C2.LimitCodes
