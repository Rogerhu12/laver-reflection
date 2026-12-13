import LTF.Integration.FixedTape

/-! Reuse slot 0 only after reading the two successor links. -/
namespace LTF.C.Hilbert.Reindex
open Formula
open Statement (inductiveAtZero backwards lower)

def answer := LocalProduct.input.change 0 80

private def indexed (a : Formula) := all 80 (all 81
  (imp (inductiveAtZero.change 0 80) (imp (succAt 80 81) (imp (succAt 81 0) a))))

def forward := indexed answer

private theorem unused {x y : Nat} (p : Formula) (h : p.occurs x = false) :
    p.allowed x y = true ∧ p.change x y = p := by
  induction p with
  | eq i j | mem i j =>
    simp [occurs] at h
    simp [allowed,change,Ne.symm h.1,Ne.symm h.2]
  | neg p ih => simp [allowed,change,(ih h).1,(ih h).2]
  | imp p q ih jh =>
    simp [occurs] at h
    simp [allowed,change,(ih h.1).1,(ih h.1).2,(jh h.2).1,(jh h.2).2]
  | all i p ih =>
    by_cases e : i = x
    · simp [allowed,change,e]
    have f : p.occurs x = false := by simpa [occurs,bne,Ne.symm e] using h
    simp [allowed,change,bne,e,f,(ih f).1,(ih f).2]

private theorem clear (p : Formula) : (p.change 0 80).occurs 0 = false := by
  induction p with
  | eq i j | mem i j =>
    simp only [change,occurs]
    split <;> split <;> simp_all <;> omega
  | neg _ ih => exact ih
  | imp _ _ ih jh => simp [change,occurs,ih,jh]
  | all i _ ih =>
    by_cases e : i = 0 <;> simp [change,occurs,e,ih]

private theorem restore (p : Formula) (h : p.bound ≤ 80) :
    (p.change 0 80).allowed 80 0 = true ∧ (p.change 0 80).change 80 0 = p := by
  induction p with
  | eq i j | mem i j =>
    simp only [Formula.bound] at h
    have a : i ≠ 80 := by omega
    have b : j ≠ 80 := by omega
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [allowed,change,hi,hj,a,b]
  | neg p ih => simp [allowed,change,(ih h).1,(ih h).2]
  | imp p q ih jh =>
    simp only [Formula.bound,Nat.max_le] at h
    simp [allowed,change,(ih h.1).1,(ih h.1).2,(jh h.2).1,(jh h.2).2]
  | all i p ih =>
    simp only [Formula.bound,Nat.max_le] at h
    have k : i ≠ 80 := by omega
    by_cases e : i = 0
    · subst i
      have a := unused (x:=80) (y:=0) p (p.above h.2)
      simp [allowed,change,a.1,a.2,p.above h.2]
    simp [allowed,change,bne,k,e,(ih h.2).1,(ih h.2).2]

/-- The outer index 0 can remain free in the surrounding context. -/
private def rebind (p : Formula) (h : p.bound ≤ 80) :
    Tree (imp (all 80 (p.change 0 80)) (all 0 p)) := by
  have t : Seq [all 80 (p.change 0 80)] (all 80 (p.change 0 80)) := Seq.top
  have u := restore p h
  have v := t.inst 0 u.1
  rw [u.2] at v
  exact (Seq.gen 0 v (by simp [Fresh,occurs,clear])).intro.proof

private def step (a : Formula) := imp (inductiveAtZero.change 0 80)
  (imp (succAt 80 1) (imp (succAt 1 0) a))

private def specialize {a : Formula} (h : a.occurs 81 = false) :
    Seq [indexed a] (step a) := by
  have t : Seq [indexed a] (indexed a) := Seq.top
  have u := unused (y:=1) a h
  have z : Seq [indexed a] (step (a.change 81 1)) :=
    t.spec.inst 1 (by
      simp only [allowed,u.1, Bool.and_true] <;> decide)
  rw [u.2] at z
  exact z

def convert (p : Formula) (f : p.occurs 1 = false) (b : p.bound ≤ 80) :
    Tree (imp (indexed (p.change 0 80)) (backwards p)) := by
  let a := p.change 0 80
  let q := imp inductiveAtZero (imp (succAt 0 1) p)
  have qb : q.bound ≤ 80 := by
    change max inductiveAtZero.bound (max (succAt 0 1).bound p.bound) ≤ 80
    exact Nat.max_le.mpr ⟨by decide,Nat.max_le.mpr ⟨by decide,b⟩⟩
  have one : a.occurs 1 = false := p.unchangedFree f (by decide)
  have last : a.occurs 81 = false := p.unchangedFree (p.above (by omega)) (by decide)
  have r : Seq [indexed a] (step a) := specialize last
  have fresh : Fresh 1 [indexed a] := by
    simp [Fresh,indexed,occurs,one,show (inductiveAtZero.change 0 80).occurs 1 = false by decide,
      show (succAt 80 81).occurs 1 = false by decide,
      show (succAt 81 0).occurs 1 = false by decide]
  have d : Seq [succAt 1 0,indexed a] (lower p) := by
    apply (Seq.mp.liftTree (rebind q qb)).mp
    apply Seq.gen 80 _ (by simp [Fresh,indexed,occurs,show (succAt 1 0).occurs 80 = false by decide])
    apply Seq.intro
    apply Seq.intro
    exact ((r.weak.weak.weak.mp Seq.top.weak).mp Seq.top).mp Seq.top.weak.weak
  exact (Seq.gen 1 d.intro fresh).intro.proof

private theorem bindBound (p : Formula) (b : p.bound ≤ 80) (n : Nat) (h : n < 80) :
    (Stage.bind p n).bound ≤ 80 := by
  induction n with
  | zero => exact b
  | succ i ih =>
    change max (i+1+1) (Stage.bind p i).bound ≤ 80
    exact Nat.max_le.mpr ⟨by omega,ih (by omega)⟩

private theorem size : LocalProduct.input.bound ≤ 80 :=
  bindBound LocalProduct.setup (by decide +kernel) 76 (by decide)

def derive : Tree (imp forward Direct.segmentGoal) :=
  convert LocalProduct.input (LocalProduct.free 1 (by decide)) size

end LTF.C.Hilbert.Reindex
