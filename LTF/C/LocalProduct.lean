import LTF.C.Distribution

/-! Discharge the distributivity field from the individual query readings
before forgetting the embedding and segment data. -/
namespace LTF.C.Hilbert.LocalProduct
open Formula
open Stage (elt g total units covered links leftData localData allColumns criticalData)
open Statement (backwards outputStep specializes contract inductiveAtZero)

def graphs := conj (conj (elt Descent.I) (elt g))
  (conj total (conj units (conj Distribution.readings covered)))

def setup := conj inductiveAtZero
  (conj (conj graphs (conj links (conj leftData Right.powers)))
    (conj localData (conj (allColumns localData) criticalData)))

def realize : Tree (imp setup Stage.initial) := by
  have s : Seq [setup] setup := Seq.top
  have h := s.second.first.first
  have l := h.second.second
  have d := ((Seq.mp.liftTree Distribution.derive).mp h.second.first).mp l.second.first
  have a : Seq [setup] Stage.algebra :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair l.first (Seq.pair d l.second.second)))
  exact (Seq.pair s.first (Seq.pair (Seq.pair a s.second.first.second) s.second.second)).intro.proof

def input := Stage.bind setup 76

set_option maxRecDepth 4096 in
theorem free (v : Nat) (h : v ≠ 0) : input.occurs v = false := by
  rw [input,Stage.free setup _ _ h]
  by_cases a : 76 < v
  · have b : setup.bound ≤ 77 := by decide
    rw [setup.above (by omega),Bool.and_false]
  simp [a]

theorem goal_free (v : Nat) (h : v ≠ 0) : (backwards input).occurs v = false := by
  have u := free v h
  simp [backwards,Statement.lower,inductiveAtZero,Statement.successor,
    Formula.iff,conj,occurs,h,u,bne]
  <;> grind (splits := 22)

/-- The extra local names are absent from the conclusion. -/
def toInitial (n : Nat) : Tree (imp (Stage.bind setup (58+n)) Stage.input) := by
  induction n with
  | zero => exact Stage.liftBind realize 58
  | succ n ih =>
    let v := 58+n+1
    let p := Stage.bind setup (58+n)
    have d : Seq [ex v p] Stage.input := by
      apply Seq.obtainEx Seq.top
      · exact (Seq.mp.liftTree ih).mp Seq.top
      · simp [Fresh,ex,occurs]
      · exact Stage.input_free _ (by unfold v; omega)
    exact d.intro.proof

def reduce : Tree (imp input Stage.output) := by
  have h : Seq [input] input := Seq.top
  exact ((Seq.mp.liftTree Stage.forget).mp ((Seq.mp.liftTree (toInitial 18)).mp h)).intro.proof

def combine {E S : Formula} (e : E.occurs 1 = false) (s : S.occurs 1 = false) :
    Tree (imp (specializes E (backwards input))
      (imp (outputStep Stage.output S) (contract E S))) := by
  let r := specializes E (backwards input)
  let Γ := [outputStep Stage.output S,r]
  have a : Seq Γ r := Seq.top.weak
  have b : Seq Γ (outputStep Stage.output S) := Seq.top
  have g : Fresh 0 Γ := by simp [Fresh,Γ,r,outputStep,specializes,occurs]
  have c : Seq Γ (outputStep input S) := by
    apply Seq.gen 0 _ g
    apply Seq.intro
    apply Seq.intro
    exact (b.spec.weak.mp Seq.top).weak.mp ((Seq.mp.liftTree reduce).mp Seq.top)
  have d := Statement.reverseTwo e (free 1 (by decide)) s
  exact (((Seq.mp.liftTree d).mp a).mp c).intro.intro.proof

end LTF.C.Hilbert.LocalProduct
