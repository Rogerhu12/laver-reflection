import LTF.GROWTH.Small.PackPeriod

/-! Endomorphism induction.  Larger nonzero rows and row zero
suffice to transport an entire row once its generator is known. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {f g : M → M}

def Morph (l m : M) (f : M → M) (i : M) :=
  ∀ j, ev C l (f i) (f j) = f (ev C m i j)

def Later (l m : M) (f : M → M) (i : M) :=
  ∀ j, lt i j → le j (P m) → Morph C l m f j

theorem recur (_ls : le l s) (ms : le m s)
    (df : Definable₂ (fun x y => f x = y)) (dg : Definable₂ (fun x y => g x = y))
    (hi : lt i (P m)) (z : Morph C l m f (num 0)) (large : Later C l m f i)
    (first : g (num 0) = f (num 0))
    (e : ∀ j, g (S j) = ev C l (g j) (f (S i))) (j : M) :
    g j = f (ev C m i j) := by
  let R := fun x => g x = f (ev C m i x)
  have d : Definable R := by unfold R; small_def
  refine induction_on j d (by unfold R; rw [first,evZero]) ?_
  intro x ih
  have p : Morph C l m f (ev C m i x) := by
    rcases evRise C ms i x with r|r
    · rw [r]; exact z
    rw [smallCut hi] at r
    exact large _ r (le_of_lt (evBound ..))
  unfold R at ih ⊢
  rw [e,ih,evStep C ms,p (S i)]

theorem fromSucc (ls : le l s) (ms : le m s)
    (df : Definable₂ (fun x y => f x = y)) (hi : lt i (P m)) (zero : f (num 0) = num 0)
    (z : Morph C l m f (num 0)) (large : Later C l m f i)
    (next : f (S i) = cut l (S (f i))) (x : M) :
    ev C l (f i) x = f (ev C m i x) := by
  apply recur C ls ms df (definableEv C l (f i)) hi z large ((evZero ..).trans zero.symm) _ x
  intro j
  rw [evStep C ls]
  exact evCongr C ls rfl (next.symm.trans (smallCut (by rw [next]; exact cutBound ..)).symm)

theorem fromGenerator (hs : lt H s) (ms : le m s)
    (df : Definable₂ (fun x y => f x = y)) (hi : lt i (P m)) (zero : f (num 0) = num 0)
    (z : Morph C (S H) m f (num 0)) (large : Later C (S H) m f i)
    (pos : lt (num 0) (f i)) (bound : lt (f i) (P (S H)))
    (agree : ∀ j, cut H (f j) = ev C H k j)
    (next : ev C (S H) (f i) (S k) = f (S i)) : Morph C (S H) m f i := by
  let g := fun x => ev C (S H) (f i) (ev C (S H) k x)
  have d : Definable₂ (fun x y => g x = y) := by unfold g; small_def
  have ls := succ_le_of_lt hs
  have start : g (num 0) = f (num 0) := by unfold g; rw [evZero,evZero,zero]
  have step (x : M) : g (S x) = ev C (S H) (g x) (f (S i)) := by
    unfold g
    rw [evDistrib C ls,next]
  intro j
  exact (evReplaceHalf C hs pos bound
    ((agree j).trans (evDown C (le_of_lt (lt_succ_self H)) k j).symm)).trans
      (recur C ls ms df d hi z large start step j)

#print axioms fromGenerator
end LTF.GROWTH.Small
