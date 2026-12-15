import LTF.EXPORT.LogicalLiterals
import LTF.EXPORT.LogicalMerge
import LTF.B.FromTape.Source

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open LTF.B.FromTape
variable {M : Type} [Ops M] [IsPA M]

/-- Reuse the independent rule at the actual placement and transfer only
the explicitly supplied earlier rows. -/
theorem readySource {P : M → Prop} {k : Nat} {xs : List M} (kind : k ≠ 0)
    (step : ∀ R : H.Prior M,
      (∀ j ys, P (H.pack j ys) → R j ys) → Source.Step R (H.pack k xs)) :
    Ready P (H.pack k xs) := by
  constructor
  · intro ρ B l c i move
    apply (Source.rule_iff (rowEnv ρ B l c i (H.pack k xs))).mpr
    apply step
    intro j ys h
    obtain ⟨w,hw,dw⟩ := move _ h
    exact ⟨w,hw,Dig.spec.mp dw⟩
  · intro a b h e
    exact (kind (num_inj.mp (pair_inj e).1)).elim

theorem readyFixed {P : M → Prop} {q h : M}
    (fixed : Source.Fixed q) (wf : P (well q h)) : Ready P (line q) := by
  apply readySource (k := 5) (xs := [q]) (by decide)
  intro R move
  exact .inr (.inr (.inr (.inr (.inr ⟨q,rfl,⟨h,move 0 [q,h] wf⟩,
    .inr (.inl (.inl fixed))⟩))))

theorem builtFixed {q : M} (fixed : Source.Fixed q) (formed : Formed q) : Built q :=
  build formed (fun _ _ wf => readyFixed fixed wf)

def closureRow (p h q : M) := B.HeadCheck.three 3 p h q

theorem readyClosureZero {P : M → Prop} (p : M) :
    Ready P (closureRow p (num 0) p) := by
  apply readySource (k := 3) (xs := [p,num 0,p]) (by decide)
  intro R _
  exact .inr (.inr (.inr (.inl ⟨p,num 0,p,rfl,.inl ⟨rfl,rfl⟩⟩)))

theorem readyClosureStep {P : M → Prop} {p h q : M}
    (prev : P (closureRow p h q)) : Ready P (closureRow p (S h) (universal h q)) := by
  apply readySource (k := 3) (xs := [p,S h,universal h q]) (by decide)
  intro R move
  exact .inr (.inr (.inr (.inl ⟨p,S h,universal h q,rfl,
    .inr ⟨h,q,rfl,move 3 [p,h,q] prev,rfl⟩⟩)))

theorem readySeparation {P : M → Prop} {p h q t : M}
    (matrix : P (well p h))
    (closure : P (closureRow (Source.separation h p) h q))
    (wf : P (well q t)) : Ready P (line q) := by
  apply readySource (k := 5) (xs := [q]) (by decide)
  intro R move
  exact .inr (.inr (.inr (.inr (.inr ⟨q,rfl,⟨t,move 0 [q,t] wf⟩,
    .inr (.inl (.inr ⟨p,h,move 0 [p,h] matrix,
      .inl (move 3 [Source.separation h p,h,q] closure)⟩))⟩))))

theorem readyReplacement {P : M → Prop} {p h q t : M}
    (matrix : P (well p h))
    (closure : P (closureRow (Source.replacement h p) h q))
    (wf : P (well q t)) : Ready P (line q) := by
  apply readySource (k := 5) (xs := [q]) (by decide)
  intro R move
  exact .inr (.inr (.inr (.inr (.inr ⟨q,rfl,⟨t,move 0 [q,t] wf⟩,
    .inr (.inl (.inr ⟨p,h,move 0 [p,h] matrix,
      .inr (move 3 [Source.replacement h p,h,q] closure)⟩))⟩))))

theorem literalBound (p : B.Fm) (h : Nat) (bound : B.ZFHelpers.span p ≤ h) :
    Certificate (well (num p.code : M) (num h)) := by
  induction p with
  | eq x y =>
    rw [codeEqual]
    have hx : x < h := by simp only [B.ZFHelpers.span] at bound; omega
    have hy : y < h := by simp only [B.ZFHelpers.span] at bound; omega
    exact Certificate.start (readyAtom (.inl rfl) (num_lt.mpr hx) (num_lt.mpr hy))
  | mem x y =>
    rw [codeMember]
    have hx : x < h := by simp only [B.ZFHelpers.span] at bound; omega
    have hy : y < h := by simp only [B.ZFHelpers.span] at bound; omega
    exact Certificate.start (readyAtom (.inr rfl) (num_lt.mpr hx) (num_lt.mpr hy))
  | neg p ih =>
    rw [codeNot]
    exact (ih bound).one (fun _ hp => readyNot hp)
  | imp p q ih jh =>
    rw [codeArrow]
    have hp : B.ZFHelpers.span p ≤ h := by simp only [B.ZFHelpers.span] at bound; omega
    have hq : B.ZFHelpers.span q ≤ h := by simp only [B.ZFHelpers.span] at bound; omega
    exact (ih hp).two (jh hq) (fun _ hp hq => readyArrow hp hq)
  | all x p ih =>
    rw [codeAll]
    have hx : x < h := by simp only [B.ZFHelpers.span] at bound; omega
    have hp : B.ZFHelpers.span p ≤ h := by simp only [B.ZFHelpers.span] at bound; omega
    exact (ih hp).one (fun _ hp => readyQuant (num_lt.mpr hx) hp)

end LTF.EXPORT.Logical
