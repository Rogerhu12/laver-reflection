import LTF.HUGE.Expressions

/-! Use all seven fixed ZF axioms and the entire separation and
replacement schemes. The checker first closes a scheme over every
name below the bound, including unused names. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm)
open LTF.B.ZFHelpers (span)
open LTF.B.FromTape.Source
open LTF.HUGE.Rows LTF.HUGE.Finite
open LTF.A.Model.Sequence (Prov)
open LTF.Transfer.Tapes (close)

def wrap (a : Fm) : Nat → Fm
  | 0 => a
  | j+1 => .all j (wrap a j)

theorem wrapProof {a : Fm} (d : Proved a) (n : Nat) : Proved (wrap a n) := by
  induction n with
  | zero => exact d
  | succ i ih => exact generalizeAt i (typed _) ih

theorem openProof {a : Fm} {n : Nat} (d : Proved (wrap a n)) : Proved a := by
  induction n with
  | zero => exact d
  | succ i ih =>
    have w := typed (wrap a i)
    exact ih (Rows.mp (typedAt w) d (specializeSelf i w))

theorem formedAt {h : Nat} {a : Fm} (lo : span a ≤ h) :
    Prov (row plain) (LTF.H.pack 0 [a.code,h]) := by
  induction a with
  | eq i j =>
    simp only [span] at lo
    exact makeWF (.inl ⟨i,j,.inl rfl,(by omega : i < h),(by omega : j < h)⟩)
  | mem i j =>
    simp only [span] at lo
    exact makeWF (.inl ⟨i,j,.inr rfl,(by omega : i < h),(by omega : j < h)⟩)
  | neg a ih =>
    exact makeWF (.inr (.inl ⟨a.code,rfl,ih lo⟩))
  | imp a b ih jh =>
    simp only [span] at lo
    exact makeWF (.inr (.inr (.inl ⟨a.code,b.code,rfl,ih (by omega),jh (by omega)⟩)))
  | all i a ih =>
    simp only [span] at lo
    exact makeWF (.inr (.inr (.inr ⟨i,a.code,rfl,(by omega : i < h),ih (by omega)⟩)))

theorem closure (p : Fm) (n : Nat) :
    Prov (row plain) (LTF.H.pack 3 [p.code,n,(wrap p n).code]) := by
  induction n with
  | zero =>
    exact close (finite (plain : SchemeData Nat))
      (.inl (.inr (.inr (.inr (.inl ⟨p.code,0,p.code,rfl,.inl ⟨rfl,rfl⟩⟩)))))
  | succ j ih =>
    exact close (finite plain) (.inl (.inr (.inr (.inr (.inl
      ⟨p.code,j+1,(wrap p (j+1)).code,rfl,.inr ⟨j,(wrap p j).code,rfl,ih,rfl⟩⟩)))))

theorem useZF {p : Fm} (h : ZF (refs (Prov (row plain))) p.code) : Proved p :=
  close (finite plain) (.inr (.inl ⟨p.code,rfl,typedAt (typed p),.inr (.inl h)⟩))

theorem fixedProof {a : Fm} (h : Fixed a.code) : Proved a := useZF (.inl h)

theorem sepCode (p : Fm) :
    (B.ZFHelpers.separation p).code = separation (span p) p.code := by
  simp only [B.ZFHelpers.separation,allCode,exCode,iffCode,memCode,andCode] <;> rfl

theorem repCode (p : Fm) :
    (B.ZFHelpers.replacement p).code = replacement (span p) p.code := by
  simp only [B.ZFHelpers.replacement,B.ZFHelpers.uniqueOutput,allCode,impCode,
    exCode,iffCode,memCode,andCode,eqCode] <;> rfl

theorem separate (p : Fm) : Proved (B.ZFHelpers.separation p) := by
  apply openProof (n := span p)
  apply useZF
  refine .inr ⟨p.code,span p,formedAt (Nat.le_refl _),.inl ?_⟩
  rw [← sepCode]
  exact closure _ _

theorem replace (p : Fm) : Proved (B.ZFHelpers.replacement p) := by
  apply openProof (n := span p)
  apply useZF
  refine .inr ⟨p.code,span p,formedAt (Nat.le_refl _),.inr ?_⟩
  rw [← repCode]
  exact closure _ _

#print axioms fixedProof
#print axioms separate
#print axioms replace
end LTF.HUGE.Standard
