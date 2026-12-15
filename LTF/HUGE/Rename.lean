import LTF.HUGE.Expressions

/-! Compile capture-free substitutions and the reverse substitution
for each fresh Henkin name into actual substitution rows. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (span above)
open LTF.B.FromTape.Source
open LTF.HUGE.Rows LTF.HUGE.Finite
open LTF.A.Model.Sequence (Prov)
open LTF.Transfer.Tapes (close)

variable {a b c d : Fm} {x y z : Nat}

def Cert (a : Fm) (x y : Nat) (b : Fm) :=
  Prov (row plain) (LTF.H.pack 2 [a.code,x,y,b.code])

theorem realize (r : Replace (refs (Prov (row plain))) a.code x y b.code) : Cert a x y b :=
  close (finite plain) (.inl (.inr (.inr (.inl ⟨_,_,_,_,rfl,r⟩))))

theorem untouched (h : a.free x = false) (y : Nat) : Cert a x y a :=
  realize (.inl ⟨clear h,rfl⟩)

theorem Cert.neg (r : Cert a x y b) : Cert a.neg x y b.neg :=
  realize (.inr (.inr (.inl ⟨a.code,b.code,rfl,rfl,r⟩)))

theorem Cert.imp (r : Cert a x y b) (s : Cert c x y d) :
    Cert (.imp a c) x y (.imp b d) :=
  realize (.inr (.inr (.inr (.inl ⟨a.code,c.code,b.code,d.code,rfl,rfl,r,s⟩))))

theorem Cert.all (r : Cert a x y b) (e : z ≠ x) (f : z ≠ y) :
    Cert (.all z a) x y (.all z b) :=
  realize (.inr (.inr (.inr (.inr ⟨z,a.code,b.code,rfl,rfl,e,f,r⟩))))

private theorem move (i x y : Nat) : Change x y i (if i = x then y else i) := by
  split
  · exact .inl ⟨by assumption,rfl⟩
  · exact .inr ⟨by assumption,rfl⟩

private theorem undo {i : Nat} (h : i ≠ y) (x : Nat) :
    Change y x (if i = x then y else i) i := by
  split
  · exact .inl ⟨rfl,by assumption⟩
  · exact .inr ⟨h,rfl⟩

theorem compile (h : a.safe x y = true) : Cert a x y (a.sub x y) := by
  induction a with
  | eq i j => exact realize (.inr (.inl ⟨i,j,_,_,move i x y,move j x y,.inl ⟨rfl,rfl⟩⟩))
  | mem i j => exact realize (.inr (.inl ⟨i,j,_,_,move i x y,move j x y,.inr ⟨rfl,rfl⟩⟩))
  | neg _ ih => exact (ih h).neg
  | imp _ _ ih jh =>
    simp only [Fm.safe,Bool.and_eq_true] at h
    exact (ih h.1).imp (jh h.2)
  | all i a ih =>
    by_cases ix : i = x
    · rw [Fm.sub,ite_eq_left ix]
      exact untouched (by simp [Fm.free,ix]) _
    by_cases iy : i = y
    · have off : a.free x = false := by
        simp [Fm.safe,iy,show y ≠ x from iy ▸ ix] at h
        exact h.1
      rw [Fm.sub,ite_eq_right ix,Fm.sub_not_free off]
      exact untouched (by simp [Fm.free,off]) _
    rw [Fm.sub,ite_eq_right ix]
    exact (ih (by simpa [Fm.safe,ix,iy] using h)).all ix iy

/-- The names in the original formula, including its bound names,
are all strictly below the new name. -/
theorem fresh (h : span a ≤ y) (x : Nat) :
    a.safe x y = true ∧ Cert (a.sub x y) y x a := by
  induction a with
  | eq i j =>
    simp only [span] at h
    exact ⟨rfl,realize (.inr (.inl ⟨_,_,i,j,undo (by omega : i ≠ y) x,
      undo (by omega : j ≠ y) x,.inl ⟨rfl,rfl⟩⟩))⟩
  | mem i j =>
    simp only [span] at h
    exact ⟨rfl,realize (.inr (.inl ⟨_,_,i,j,undo (by omega : i ≠ y) x,
      undo (by omega : j ≠ y) x,.inr ⟨rfl,rfl⟩⟩))⟩
  | neg _ ih =>
    obtain ⟨ok,r⟩ := ih h
    exact ⟨ok,r.neg⟩
  | imp a b ih jh =>
    obtain ⟨ok,r⟩ := ih (Nat.le_trans (Nat.le_max_left _ _) h)
    obtain ⟨ok',r'⟩ := jh (Nat.le_trans (Nat.le_max_right _ _) h)
    exact ⟨by simp [Fm.safe,ok,ok'],r.imp r'⟩
  | all i a ih =>
    by_cases e : i = x
    · rw [Fm.sub,ite_eq_left e]
      exact ⟨by simp [Fm.safe,e],untouched (above h) x⟩
    simp only [span] at h
    have ne : i ≠ y := by omega
    obtain ⟨ok,r⟩ := ih (by omega)
    rw [Fm.sub,ite_eq_right e]
    exact ⟨by simp [Fm.safe,ne,ok],r.all ne e⟩

theorem drops (h : a.safe x y = true) (ne : y ≠ x) : (a.sub x y).free x = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨j,_,e⟩ := (Fm.free_sub h x).mp bad
  by_cases same : j = x <;> simp [Fm.setAt,same,ne] at e

theorem inst (r : Cert a x y b) : Proved (.imp (.all x a) b) :=
  logical (((typed a).all x).imp (typed b))
    (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,r,.inl rfl⟩)))))

theorem subst (r : Cert a x y b) : Proved (.imp (.eq x y) (.imp a b)) :=
  logical ((typedEq plain x y).imp ((typed a).imp (typed b)))
    (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,r,.inr rfl⟩)))))

theorem refl (x : Nat) : Proved (.eq x x) :=
  logical (typedEq plain x x) (.inr (.inr (.inr (.inr (.inl ⟨x,rfl⟩)))))

#print axioms fresh
#print axioms inst
#print axioms subst
end LTF.HUGE.Standard
