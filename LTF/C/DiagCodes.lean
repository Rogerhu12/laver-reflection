import LTF.C.LimitRead

/-! Equality syntax, the two truth sets and named assignment coordinates. -/
namespace LTF.C.Hilbert.C2.DiagCodes
open LTF Formula Ordered EntryCanon OpenB
open Geometry (Rule)
open AtomicClause (maps sat₀ sat₁ bundle)
set_option maxRecDepth 8192

def equal (i j c : Nat) := ex 13 (conj (op 13 i j)
  (ex 14 (conj (vacuous 14) (op c 14 13))))
def eg (i j c : Nat) := conj (mem i 6) (conj (mem j 6) (equal i j c))
def eqAt (s i j x y : Nat) := conj (query s i x) (conj (query s j y) (eq x y))
def eqValue (s i j : Nat) := ex 45 (ex 46 (eqAt s i j 45 46))
def eqForms := all 50 (all 51 (all 52 (imp (eg 50 51 52) (mem 52 7))))
def eqRule (s r : Nat) := all 50 (all 51 (all 52 (imp (eg 50 51 52)
  (iff (query r 52 s) (eqValue s 50 51)))))
def eqClauses (v r : Nat) := all 10 (imp (maps 10 6 v) (eqRule 10 r))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

def eqExists : Tree (ex 33 (equal 31 32 33)) := by
  have a : Seq [] (ex 13 (op 13 31 32)) := Alpha.convert pairs.spec.spec (by decide)
  have b : Seq [] (ex 14 (vacuous 14)) :=
    Alpha.convert (Seq.mp.liftTree (SyntaxTags.labelExists 0)) (by decide +kernel)
  have c : Seq [] (ex 33 (op 33 14 13)) :=
    Alpha.convert ((pairs.inst 14 (by decide)).inst 13 (by decide)) (by decide)
  have r : Seq [] (ex 33 (equal 31 32 33)) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 13 (Seq.pair Seq.top.weak.weak
      (Seq.witness 14 (Seq.pair Seq.top.weak Seq.top))))
  exact r.proof

private def form : Rule AtomicClause.generated eqForms := by
  let Γ := [eg 50 51 52,AtomicClause.generated]
  have h : Seq Γ AtomicClause.generated := Seq.top.weak
  have d : Seq Γ (eg 50 51 52) := Seq.top
  have t := ((h.inst 50 (by decide)).inst 51 (by decide)).inst 52 (by decide)
  have b : Seq Γ (imp (neg (equal 50 51 52)) (LimitCodes.atomic 50 51 52)) :=
    Seq.intro (Seq.boom d.second.second.weak Seq.top)
  have m := t.mp (Seq.pair d.first (Seq.pair d.second.first b))
  have u := Seq.gen 52 m.intro (fresh (by decide))
  have v := Seq.gen 51 u (fresh (by decide))
  exact (Seq.gen 50 v (fresh (by decide))).intro.proof

def eqForm : Rule LimitCodes.structureLaws eqForms := by
  have h : Seq [LimitCodes.structureLaws] LimitCodes.structureLaws := Seq.top
  exact ((Seq.mp.liftTree form).mp h.first.first).intro.proof

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 56 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 56 p q e)).mp h

private def src : Tree (imp sat₀ (eqClauses 3 8)) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (eqRule 10 8) :=
    convert t.first (by decide +kernel)
  have fr : Fresh 10 [sat₀] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₀,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 3 7 8).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 d.intro fr).intro.proof

private def dst : Tree (imp sat₁ (eqClauses 4 9)) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (eqRule 10 9) :=
    convert t.first (by decide +kernel)
  have fr : Fresh 10 [sat₁] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [sat₁,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.tarski (6 : Fin 10) 4 7 9).bounded 10 (by decide +kernel)
  exact (Seq.gen 10 d.intro fr).intro.proof

def eqRead : Rule bundle (eqClauses 3 8) := by
  have h : Seq [bundle] bundle := Seq.top
  exact ((Seq.mp.liftTree src).mp h.second.first).intro.proof

def eqReadTarget : Rule bundle (eqClauses 4 9) := by
  have h : Seq [bundle] bundle := Seq.top
  exact ((Seq.mp.liftTree dst).mp h.second.second.first).intro.proof

def eqReadNamed : Tree (all 50 (all 51 (all 52 (imp Coordinate.index (imp (Coordinate.total 50 6)
    (imp (Coordinate.name 50 51 52) (iff (eqValue 50 20 21) (eq 51 52)))))))) := by
  let Γ := [Coordinate.name 50 51 52,Coordinate.total 50 6,Coordinate.index]
  have h : Seq Γ (Coordinate.name 50 51 52) := Seq.top
  have i : Seq Γ Coordinate.index := Seq.top.weak.weak
  have d : Seq Γ (imp (Coordinate.total 50 6) (Coordinate.single 50 6)) :=
    (Seq.mp.liftTree Coordinate.unique).spec.inst 6 (by decide)
  have u := d.mp Seq.top.weak
  have a : Seq Γ (imp (mem 20 6) (Coordinate.singleAt 50 20)) := u.inst 20 (by decide)
  have b : Seq Γ (imp (mem 21 6) (Coordinate.singleAt 50 21)) := u.inst 21 (by decide)
  have x : Seq Γ (imp (query 50 20 45) (imp (query 50 20 51) (eq 45 51))) :=
    ((a.mp i.first).inst 45 (by decide)).inst 51 (by decide)
  have y : Seq Γ (imp (query 50 21 46) (imp (query 50 21 52) (eq 46 52))) :=
    ((b.mp i.second).inst 46 (by decide)).inst 52 (by decide)
  have f : Seq Γ (imp (eqValue 50 20 21) (eq 51 52)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := eqAt 50 20 21 45 46 :: ex 46 (eqAt 50 20 21 45 46) :: eqValue 50 20 21 :: Γ
    have v : Seq Δ (eqAt 50 20 21 45 46) := Seq.top
    have e := (x.weak.weak.weak.mp v.first).mp h.first.weak.weak.weak
    have g := (y.weak.weak.weak.mp v.second.first).mp h.second.weak.weak.weak
    have m : Seq Δ (eq 51 46) := eqMove e v.second.second rfl
    exact eqMove g m rfl
  have r : Seq Γ (imp (eq 51 52) (eqValue 50 20 21)) := by
    apply Seq.intro
    let Δ := eq 51 52 :: Γ
    have v : Seq Δ (eqAt 50 20 21 51 52) := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    have w : Seq Δ (ex 46 (eqAt 50 20 21 51 46)) := by
      apply Seq.deny v.weak
      have n : Seq (all 46 (neg (eqAt 50 20 21 51 46))::Δ) (all 46 (neg (eqAt 50 20 21 51 46))) :=
        Seq.top
      exact n.inst 52 (by decide)
    apply Seq.deny w.weak
    have n : Seq (all 45 (neg (ex 46 (eqAt 50 20 21 45 46)))::Δ)
        (all 45 (neg (ex 46 (eqAt 50 20 21 45 46)))) := Seq.top
    exact n.inst 51 (by decide)
  exact Tree.generalize 50 (Tree.generalize 51 (Tree.generalize 52
    (Seq.pair f r).intro.intro.intro.proof))

def eqReading (i j : Nat) := all 55 (all 56 (all 57
  (imp (conj (mem i 6) (mem j 6)) (imp (Coordinate.total 55 6)
    (imp (conj (query 55 i 56) (query 55 j 57)) (iff (eqValue 55 i j) (eq 56 57)))))))

def eqReadRule : Tree (all 53 (all 54 (eqReading 53 54))) := by
  let d := Tree.generalize 20 (Tree.generalize 21 eqReadNamed)
  have h : Seq [] (all 50 (all 51 (all 52 (imp (conj (mem 53 6) (mem 54 6))
      (imp (Coordinate.total 50 6) (imp (conj (query 50 53 51) (query 50 54 52))
      (iff (eqValue 50 53 54) (eq 51 52)))))))) :=
    ((Seq.mp.liftTree d).inst 53 (by decide)).inst 54 (by decide)
  have u : Seq [] (eqReading 53 54) := Alpha.convert h (by decide +kernel)
  exact Tree.generalize 53 (Tree.generalize 54 u.proof)

#print axioms eqExists
#print axioms eqForm
#print axioms eqRead
#print axioms eqReadTarget
#print axioms eqReadRule
end LTF.C.Hilbert.C2.DiagCodes
