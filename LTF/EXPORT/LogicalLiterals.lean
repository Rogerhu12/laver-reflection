import LTF.EXPORT.LogicalRules

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open LTF.B.HeadCheck (numCons)
variable {M : Type} [Ops M] [IsPA M]

theorem codeEqual (x y : Nat) :
    (num (B.Fm.eq x y).code : M) = eqCode (num x) (num y) := by
  simp only [B.Fm.code,B.node,B.encList,numCons] <;> rfl

theorem codeMember (x y : Nat) :
    (num (B.Fm.mem x y).code : M) = memCode (num x) (num y) := by
  simp only [B.Fm.code,B.node,B.encList,numCons] <;> rfl

theorem codeNot (a : B.Fm) : (num (B.Fm.neg a).code : M) = notCode (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,numCons] <;> rfl

theorem codeArrow (a b : B.Fm) :
    (num (B.Fm.imp a b).code : M) = arrow (num a.code) (num b.code) := by
  simp only [B.Fm.code,B.node,B.encList,numCons] <;> rfl

theorem codeAll (x : Nat) (a : B.Fm) :
    (num (B.Fm.all x a).code : M) = universal (num x) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,numCons] <;> rfl

theorem literalFormed (a : B.Fm) : Formed (num a.code : M) := by
  induction a with
  | eq x y => rw [codeEqual]; exact Formed.equal _ _
  | mem x y => rw [codeMember]; exact Formed.member _ _
  | neg a ih => rw [codeNot]; exact ih.not
  | imp a b ih jh => rw [codeArrow]; exact ih.arrow jh
  | all x a ih => rw [codeAll]; exact Formed.all _ ih

theorem literalSelf (a : B.Fm) : Self (num a.code : M) := by
  induction a with
  | eq x y => rw [codeEqual]; exact Self.equal _ _
  | mem x y => rw [codeMember]; exact Self.member _ _
  | neg a ih => rw [codeNot]; exact ih.not
  | imp a b ih jh => rw [codeArrow]; exact ih.arrow jh
  | all x a ih => rw [codeAll]; exact Self.all _ ih

theorem literalAbsent (a : B.Fm) (x : M)
    (fresh : ∀ v : Nat, a.free v = true → (num v : M) ≠ x) :
    Absent (num a.code) x := by
  induction a with
  | eq i j =>
    rw [codeEqual]
    exact Absent.equal (fresh i (by simp [B.Fm.free])) (fresh j (by simp [B.Fm.free]))
  | mem i j =>
    rw [codeMember]
    exact Absent.member (fresh i (by simp [B.Fm.free])) (fresh j (by simp [B.Fm.free]))
  | neg a ih =>
    rw [codeNot]
    exact (ih fresh).not
  | imp a b ih jh =>
    rw [codeArrow]
    exact (ih (fun v h => fresh v (by simp [B.Fm.free,h]))).arrow
      (jh (fun v h => fresh v (by simp [B.Fm.free,h])))
  | all i a ih =>
    rw [codeAll]
    classical
    by_cases e : (num i : M) = x
    · subst x
      exact Absent.bound _ _
    · apply Absent.all
      apply ih
      intro v hv
      by_cases vi : v = i
      · subst v
        exact e
      · exact fresh v (by simp [B.Fm.free,vi,hv])

theorem literalAbsentAt (a : B.Fm) (x : Nat) (fresh : a.free x = false) :
    Absent (num a.code : M) (num x) := by
  apply literalAbsent
  intro v hv e
  have vx : v = x := num_inj.mp e
  subst v
  simp [fresh] at hv

theorem literalNamed (a : B.Fm) (x : Nat)
    (fresh : ∀ v : Nat, v ≠ x → a.free v = false) : Named (num x : M) (num a.code) := by
  refine ⟨literalFormed a,literalSelf a,?_⟩
  intro y hy
  apply literalAbsent
  intro v hv e
  by_cases vx : v = x
  · subst v
    exact hy e.symm
  · have noFree := fresh v vx
    simp [noFree] at hv

theorem literalNameChange (x y i : Nat) :
    NameChange (num x : M) (num y) (num i) (num (if i = x then y else i)) := by
  by_cases e : i = x
  · subst i
    simp only [if_pos rfl]
    exact .inl ⟨rfl,rfl⟩
  · simp only [if_neg e]
    exact .inr ⟨fun h => e (num_inj.mp h),rfl⟩

theorem literalSubAbsent (a : B.Fm) (x y : Nat) (fresh : a.free x = false) :
    a.sub x y = a := by
  induction a with
  | eq i j | mem i j =>
    have ix : i ≠ x := by
      intro e
      subst i
      simp [B.Fm.free] at fresh
    have jx : j ≠ x := by
      intro e
      subst j
      simp [B.Fm.free] at fresh
    simp [B.Fm.sub,ix,jx]
  | neg a ih => exact congrArg B.Fm.neg (ih fresh)
  | imp a b ih jh =>
    rw [B.Fm.free,Bool.or_eq_false_iff] at fresh
    simp only [B.Fm.sub,ih fresh.1,jh fresh.2]
  | all i a ih =>
    by_cases ix : i = x
    · simp [B.Fm.sub,ix]
    · have xi : x ≠ i := Ne.symm ix
      have af : a.free x = false := by simpa [B.Fm.free,xi] using fresh
      simp [B.Fm.sub,ix,ih af]

theorem literalReplaced (a : B.Fm) (x y : Nat) (safe : a.safe x y = true) :
    Replaced (num a.code : M) (num x) (num y) (num (a.sub x y).code) := by
  induction a with
  | eq i j =>
    simp only [B.Fm.sub,codeEqual]
    exact Replaced.atom 0 (.inl rfl) (literalNameChange x y i) (literalNameChange x y j)
  | mem i j =>
    simp only [B.Fm.sub,codeMember]
    exact Replaced.atom 1 (.inr rfl) (literalNameChange x y i) (literalNameChange x y j)
  | neg a ih =>
    simp only [B.Fm.sub,codeNot]
    exact (ih safe).not
  | imp a b ih jh =>
    rw [B.Fm.safe,Bool.and_eq_true] at safe
    simp only [B.Fm.sub,codeArrow]
    exact (ih safe.1).arrow (jh safe.2)
  | all i a ih =>
    by_cases ix : i = x
    · subst i
      simp only [B.Fm.sub,if_pos rfl,codeAll]
      exact Replaced.absent (Absent.bound _ _) (num y)
    · by_cases iy : i = y
      · have yx : y ≠ x := fun e => ix (iy.trans e)
        have ax : a.free x = false := by
          have parts : a.free x = false ∧ a.safe x y = true := by
            simpa [B.Fm.safe,iy,yx] using safe
          exact parts.1
        have allFresh : (B.Fm.all i a).free x = false := by simp [B.Fm.free,ax]
        have same := literalSubAbsent (B.Fm.all i a) x y allFresh
        rw [same]
        exact Replaced.absent (literalAbsentAt _ x allFresh) (num y)
      · have subSafe : a.safe x y = true := by simpa [B.Fm.safe,ix,iy] using safe
        simp only [B.Fm.sub,if_neg ix,codeAll]
        exact Replaced.all (fun e => ix (num_inj.mp e)) (fun e => iy (num_inj.mp e))
          (ih subSafe)

end LTF.EXPORT.Logical
