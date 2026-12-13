/- Adapted for the G14 column construction from LTF/UG3/FourVary.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FourCode
import LTF.UG2.Column.Update

/-! Reassigning one coordinate is possible for every new value in the
    structure. Conversely every assignment agreeing off that coordinate
    names such a value, with the same other three entries. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private def reverse {Γ : List Formula} {i j : Nat} (e : Seq Γ (neg (eq i j))) :
    Seq Γ (neg (eq j i)) := by
  have t : Seq (eq j i::Γ) (eq j i) := Seq.top
  have u : Seq (eq j i::Γ) (neg (eq i i)) := by
    have s : Seq (eq j i::Γ) (neg ((eq i j).change j i)) := eqMove t e.weak rfl
    simpa [change] using s
  exact Seq.deny (Seq.ax (.refl i)) u

private def keepAt (a b i : Nat) := imp (off i 10 11)
  (imp (neg (eq a i)) (imp (query 10 a b) (query 11 a b)))

private def keepEntries : Tree (all 57 (all 58 (all 59 (keepAt 57 58 59)))) := by
  let Γ := [query 10 57 58,neg (eq 57 59),off 59 10 11]
  have h : Seq Γ (off 59 10 11) := Seq.top.weak.weak
  have u : Seq Γ (imp (conj (neg (eq 57 59)) (query 10 57 58)) (query 11 57 58)) :=
    (h.inst 57 (by decide)).inst 58 (by decide)
  have t := u.mp (Seq.pair Seq.top.weak Seq.top)
  exact .generalize 57 (.generalize 58 (.generalize 59 t.intro.intro.intro.proof))

private def step (i : Nat) := conj Four.axes
  (conj (marks 10) (conj (off (slot i) 10 11) (query 11 (slot i) 56)))
private def replaceOne (i : Nat) (hi : Name i) : Rule (step i) ((marks 11).change i 56) := by
  have h : Seq [step i] (step i) := Seq.top
  have d := h.first.second.second.second.second
  have x := h.second.first
  have y := h.second.second.first
  have z := h.second.second.second
  have t : Seq [step i] (all 57 (all 58 (all 59 (keepAt 57 58 59)))) := Seq.mp.liftTree keepEntries
  cases (slotCase i hi)
  · have k1 : Seq [step 31] (keepAt 21 32 20) :=
      ((t.inst 21 (by decide)).inst 32 (by decide)).inst 20 (by decide)
    have e1 := ((k1.mp y).mp (reverse d.first)).mp x.second.first
    have k2 : Seq [step 31] (keepAt 23 33 20) :=
      ((t.inst 23 (by decide)).inst 33 (by decide)).inst 20 (by decide)
    have e2 := ((k2.mp y).mp (reverse d.second.first)).mp x.second.second.first
    have k3 : Seq [step 31] (keepAt 24 34 20) :=
      ((t.inst 24 (by decide)).inst 34 (by decide)).inst 20 (by decide)
    have e3 := ((k3.mp y).mp (reverse d.second.second.first)).mp x.second.second.second
    exact (Seq.pair z (Seq.pair e1 (Seq.pair e2 e3))).intro.proof
  · have k0 : Seq [step 32] (keepAt 20 31 21) :=
      ((t.inst 20 (by decide)).inst 31 (by decide)).inst 21 (by decide)
    have e0 := ((k0.mp y).mp d.first).mp x.first
    have k2 : Seq [step 32] (keepAt 23 33 21) :=
      ((t.inst 23 (by decide)).inst 33 (by decide)).inst 21 (by decide)
    have e2 := ((k2.mp y).mp (reverse d.second.second.second.first)).mp x.second.second.first
    have k3 : Seq [step 32] (keepAt 24 34 21) :=
      ((t.inst 24 (by decide)).inst 34 (by decide)).inst 21 (by decide)
    have e3 := ((k3.mp y).mp (reverse d.second.second.second.second.first)).mp x.second.second.second
    exact (Seq.pair e0 (Seq.pair z (Seq.pair e2 e3))).intro.proof
  · have k0 : Seq [step 33] (keepAt 20 31 23) :=
      ((t.inst 20 (by decide)).inst 31 (by decide)).inst 23 (by decide)
    have e0 := ((k0.mp y).mp d.second.first).mp x.first
    have k1 : Seq [step 33] (keepAt 21 32 23) :=
      ((t.inst 21 (by decide)).inst 32 (by decide)).inst 23 (by decide)
    have e1 := ((k1.mp y).mp d.second.second.second.first).mp x.second.first
    have k3 : Seq [step 33] (keepAt 24 34 23) :=
      ((t.inst 24 (by decide)).inst 34 (by decide)).inst 23 (by decide)
    have e3 := ((k3.mp y).mp (reverse d.second.second.second.second.second)).mp x.second.second.second
    exact (Seq.pair e0 (Seq.pair e1 (Seq.pair z e3))).intro.proof
  · have k0 : Seq [step 34] (keepAt 20 31 24) :=
      ((t.inst 20 (by decide)).inst 31 (by decide)).inst 24 (by decide)
    have e0 := ((k0.mp y).mp d.second.second.first).mp x.first
    have k1 : Seq [step 34] (keepAt 21 32 24) :=
      ((t.inst 21 (by decide)).inst 32 (by decide)).inst 24 (by decide)
    have e1 := ((k1.mp y).mp d.second.second.second.second.first).mp x.second.first
    have k2 : Seq [step 34] (keepAt 23 33 24) :=
      ((t.inst 23 (by decide)).inst 33 (by decide)).inst 24 (by decide)
    have e2 := ((k2.mp y).mp d.second.second.second.second.second).mp x.second.second.first
    exact (Seq.pair e0 (Seq.pair e1 (Seq.pair e2 z))).intro.proof

def changed (v i : Nat) := conj (maps 11 6 v) ((marks 11).change i 56)
def varAt (v i : Nat) := switched v (slot i) 10 11
def forward (v i : Nat) := all 56 (imp (mem 56 v) (ex 11 (conj (varAt v i) (changed v i))))
def backward (v i : Nat) := all 11 (imp (varAt v i) (ex 56 (conj (mem 56 v) (changed v i))))
def World (v : Nat) : Prop := v = 3 ∨ v = 4

inductive Side : Nat → Type where
  | low : Side 3
  | high : Side 4

def side (v : Nat) (d : World v) : Side v := by
  by_cases h : v = 3
  · exact h.symm ▸ Side.low
  have u : v = 4 := Or.resolve_left d h
  exact u.symm ▸ Side.high

private def edit (v i : Nat) := imp (conj (maps 10 6 v) (conj (mem (slot i) 6) (mem 56 v)))
  (ex 11 (conj (maps 11 6 v) (conj (off (slot i) 10 11) (query 11 (slot i) 56))))

private def modifyAt (v i : Nat) (d : World v) (hi : Name i) : Tree (edit v i) := by
  have t : Seq [] (all 3 (all 20 (all 31 (imp
      (conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3)))
      (ex 46 (conj (maps 46 6 3) (conj (off 20 45 46) (query 46 20 31)))))))) :=
    ⟨.generalize 3 (.generalize 20 (.generalize 31 Four.update))⟩
  let aux := all 64 (all 65 (all 66 (imp
    (conj (maps 10 6 64) (conj (mem 65 6) (mem 66 64)))
    (ex 11 (conj (maps 11 6 64) (conj (off 65 10 11) (query 11 65 66)))))))
  have g : Seq [] aux := by
    have u : Seq [] (all 45 (all 3 (all 20 (all 31 (imp
        (conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3)))
        (ex 46 (conj (maps 46 6 3) (conj (off 20 45 46) (query 46 20 31))))))))) :=
      ⟨.generalize 45 t.proof⟩
    exact alpha (u.inst 10 (by decide)) (by decide)
  have a : Seq [] (edit v i) := by
    cases (side v d) <;> cases (slotCase i hi)
    · exact ((g.inst 3 (by decide)).inst 20 (by decide)).inst 56 (by decide)
    · exact ((g.inst 3 (by decide)).inst 21 (by decide)).inst 56 (by decide)
    · exact ((g.inst 3 (by decide)).inst 23 (by decide)).inst 56 (by decide)
    · exact ((g.inst 3 (by decide)).inst 24 (by decide)).inst 56 (by decide)
    · exact ((g.inst 4 (by decide)).inst 20 (by decide)).inst 56 (by decide)
    · exact ((g.inst 4 (by decide)).inst 21 (by decide)).inst 56 (by decide)
    · exact ((g.inst 4 (by decide)).inst 23 (by decide)).inst 56 (by decide)
    · exact ((g.inst 4 (by decide)).inst 24 (by decide)).inst 56 (by decide)
  exact a.proof

private def settings (v : Nat) := conj Four.axes (env v 10)

private def make (v i : Nat) (d : World v) (hi : Name i) :
    Rule (settings v) (forward v i) := by
  let Γ := [mem 56 v,settings v]
  have h : Seq Γ (settings v) := Seq.top.weak
  have x := (Seq.mp.liftTree (getSlot hi)).mp h.first
  have e := (Seq.mp.liftTree (modifyAt v i d hi)).mp
    (Seq.pair h.second.first (Seq.pair x (Seq.top (p := mem 56 v))))
  have y : Seq Γ (ex 11 (conj (varAt v i) (changed v i))) := by
    apply Seq.obtainEx e _ (fresh (by cases (side v d) <;> decide)) (by simp [ex,occurs])
    let u := conj (maps 11 6 v) (conj (off (slot i) 10 11) (query 11 (slot i) 56))
    have t : Seq (u::Γ) u := Seq.top
    have r := (Seq.mp.liftTree (replaceOne i hi)).mp
      (Seq.pair h.first.weak (Seq.pair h.second.second.weak t.second))
    exact Seq.witness 11 (Seq.pair (Seq.pair t.first t.second.first) (Seq.pair t.first r))
  exact (Seq.gen 56 y.intro (fresh (by cases (side v d) <;> decide))).intro.proof

private def extract (v i : Nat) (d : World v) (hi : Name i) :
    Rule (settings v) (backward v i) := by
  let Γ := [varAt v i,settings v]
  have h : Seq Γ (settings v) := Seq.top.weak
  have x := (Seq.mp.liftTree (getSlot hi)).mp h.first
  have a : Seq Γ (varAt v i) := Seq.top
  have m : Seq Γ (ex 56 (query 11 (slot i) 56)) := by
    have u : Seq Γ (imp (mem (slot i) 6)
        (ex 37 ((LevelQuery.unique 11).change 36 (slot i)))) :=
      a.first.first.second.inst (slot i) (by cases (slotCase i hi) <;> decide)
    have k : Seq Γ (ex 37 (query 11 (slot i) 37)) := by
      apply Seq.obtainEx (u.mp x) _ (fresh (by
        cases (side v d) <;> cases (slotCase i hi) <;> decide)) (by simp [ex,occurs])
      have b : Seq (((LevelQuery.unique 11).change 36 (slot i))::Γ)
          (conj (query 11 (slot i) 37)
            (all 38 (imp (query 11 (slot i) 38) (eq 37 38)))) := by
        cases (slotCase i hi) <;> exact Seq.top
      exact Seq.witness 37 b.first
    exact alpha k (by cases (slotCase i hi) <;> decide)
  have r : Seq Γ (imp (query 11 (slot i) 56) (mem 56 v)) := by
    cases (side v d) <;> cases (slotCase i hi)
    · exact (a.first.second.inst 20 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 21 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 23 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 24 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 20 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 21 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 23 (by decide)).inst 56 (by decide)
    · exact (a.first.second.inst 24 (by decide)).inst 56 (by decide)
  have y : Seq Γ (ex 56 (conj (mem 56 v) (changed v i))) := by
    apply Seq.obtainEx m _ (fresh (by
      cases (side v d) <;> cases (slotCase i hi) <;> decide)) (by simp [ex,occurs])
    have b : Seq (query 11 (slot i) 56::Γ) (query 11 (slot i) 56) := Seq.top
    have u := (Seq.mp.liftTree (replaceOne i hi)).mp (Seq.pair h.first.weak
      (Seq.pair h.second.second.weak (Seq.pair a.second.weak b)))
    exact Seq.witness 56 (Seq.pair (r.weak.mp b) (Seq.pair a.first.weak u))
  exact (Seq.gen 11 y.intro (fresh (by cases (side v d) <;> decide))).intro.proof

def vary (v i : Nat) (d : World v) (hi : Name i) :
    Rule (conj Four.axes (env v 10)) (conj (forward v i) (backward v i)) :=
  both (make v i d hi) (extract v i d hi)

end LTF.UG2.Column.Three
