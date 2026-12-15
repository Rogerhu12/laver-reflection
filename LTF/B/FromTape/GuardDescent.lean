import LTF.B.FromTape.GuardRead
import LTF.B.FromTape.Common

/-! Natural guards in an open prefix. The lower bounds on the
temporary follow from the two source formula codes in the shifts. -/
namespace LTF.B.FromTape.Change
open LTF.A.Model
open Source (equal impS negS allS andS exS)
open Translate.Graph (natZ)
open Natural (core localized)
variable {M : Type} [Ops M] [IsPA M] {a b c d t x y i k : M}

private theorem left {j : Nat} (u : lt (H.pack j [a,b]) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) u

private theorem right {j : Nat} (u : lt (H.pack j [a,b]) t) : lt b t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) u

private theorem unary (u : lt (negS a) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) u

private theorem conjunct (u : lt (andS a b) t) : lt b t :=
  unary (right (j := 3) (unary u))

private theorem existBody (u : lt (exS x a) t) : lt a t :=
  unary (right (j := 4) (unary u))

private theorem limit (u : lt (test x a b c d) t) : lt d t := by
  have u₁ : lt (guardBody x a b c d) t := right (j := 4) u
  have u₂ : lt (andS (exS b (startBody a b c)) (allS b (stepBody a b c d))) t :=
    left (j := 3) u₁
  have u₃ : lt (allS b (stepBody a b c d)) t := conjunct u₂
  have u₄ : lt (stepBody a b c d) t := right (j := 4) u₃
  have u₅ : lt (exS c (endBody a b c d)) t := right (j := 3) u₄
  have u₆ : lt (endBody a b c d) t := existBody u₅
  have u₇ : lt (allS d (succBody b c d)) t := conjunct u₆
  exact left (j := 4) u₇

private theorem push {n : Nat} (h : lt (num n) a) (k : lt a b) :
    lt (num (n+1)) b := by
  rw [numeral n]
  exact lt_of_le_of_lt (succ_le_of_lt h) k

private theorem plusTwo {n : Nat} (h : lt (num n) a) : lt (num (n+2)) (negS a) :=
  push (push h (fst_lt_pair a (num 0))) (snd_lt_pair (num 2) _)

private theorem plusThree {n j : Nat} (h : lt (num n) b) : lt (num (n+3)) (H.pack j [a,b]) :=
  push (push (push h (fst_lt_pair b (num 0))) (snd_lt_pair a _)) (snd_lt_pair (num j) _)

private theorem tower (h : lt (localized y) t) : lt (num 7) t := by
  have h₀ : lt (num 0 : M) (andS (equal (num 0) y) core) := pair_pos _ _
  have h₇ : lt (num 7 : M) (localized y) :=
    plusTwo (plusThree (j := 4) (a := num 0) (plusTwo h₀))
  exact lt_trans h₇ h

theorem guardBounds {e q : M}
    (u : lt (allS x (negS (andS (natZ x a) e))) t)
    (v : lt (allS y (negS (andS (localized y) q))) t) :
    lt (num 7) t ∧ lt (S (S (S a))) t := by
  have low {i j w : M} (r : lt (allS i (negS (andS j w))) t) : lt j t :=
    left (j := 3) (unary (unary (right (j := 4) r)))
  exact ⟨tower (low v),limit (x := x) (a := a) (b := S a) (c := S (S a))
    (d := S (S (S a))) (low u)⟩

theorem opened (h : lt x a) (hy : num 0 ≠ y)
    (u : Fresh.Shift x t (natZ x a) i) (v : Fresh.Shift y t (localized y) k) :
    i = natZ t a ∧ k = localized t ∧ Pad.Both i k := by
  have small : lt (S (S (S a))) t :=
    limit (x := x) (a := a) (b := S a) (c := S (S a)) (d := S (S (S a))) u.view.1
  have w := compareGuard (tower v.view.1) small
  have p := Result.source (t := t) h i u
  have q := Result.localAt (t := t) hy k v
  refine ⟨p,q,?_⟩
  rw [p,q]
  exact w

#check opened
#print axioms opened
end LTF.B.FromTape.Change

namespace LTF.B.FromTape.Witness
open LTF.A.Model
open Source (negS allS andS exS)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
open Translate (guardAt Derives)
open Translate.Graph (natZ)
variable {M : Type} [Ops M] {B c l d j a z g : M} {E : M → Prop}

/-- A purely syntactic condition on the environment. Earlier assignments
preserve the inner binders and guards. Opening one more name extends
the environment, adding the source natural-number formula to C. -/
def LiftEnv (E : M → Prop) (B c l : M) :=
  ∀ d j a g v, H.Seen B c l 2 [d,pair (S j) a,exS d (andS (natZ d (S d)) g)] →
    H.Seen B c l 2 [S d,pair j a,g] → Formed (andS (natZ d (S d)) g) →
    Derives (H.pack 5 [j,a,S d,v]) → Formed v →
    ∀ C s u, Env E d (exS d (andS (natZ d (S d)) g))
      (exS (add d (num 3)) (andS (guardAt d) v)) C s u →
    ∃ e q,
      s = exS d (andS (natZ d (S d)) e) ∧
      u = exS (add d (num 3)) (andS (guardAt d) q) ∧
      Formed (andS (natZ d (S d)) e) ∧ Formed (andS (guardAt d) q) ∧
      ∀ t r w, lt (allS d (negS (andS (natZ d (S d)) e))) t →
        lt (allS (add d (num 3)) (negS (andS (guardAt d) q))) t → lt C t →
        Shift d t e r → Shift (add d (num 3)) t q w →
        Env E (S d) g v (andS C (natZ t (S d))) r w

variable [IsPA M]

private theorem guardAtDigit (ok : Translate.Checked B c l)
    (row : H.Seen B c l 2 [d,pair (S j) a,exS d (andS z g)]) :
    z = natZ d (S d) := by
  obtain ⟨m,hm,dg⟩ := row
  obtain ⟨r,dr,s⟩ := ok m hm
  rw [H.digit_unique dr dg] at s
  obtain ⟨k,p,eq,h⟩ := s.block
  have ek := (pair_inj eq).1
  rcases h with ⟨e,_⟩|⟨_,f,_,_,e⟩
  · exact (succ_ne_zero j (ek.trans e)).elim
  · have stripNeg {i j : M} (e : negS i = negS j) : i = j := (pair_inj (pair_inj e).2).1
    have stripAll {i j : M} (e : allS d i = allS d j) : i = j :=
      (pair_inj (pair_inj (pair_inj e).2).2).1
    have body : andS z g = andS (natZ d (S d)) f := stripNeg (stripAll (stripNeg e))
    exact (pair_inj (pair_inj (stripNeg body)).2).1

theorem LiftEnv.descend (h : LiftEnv E B c l) (ok : Translate.Checked B c l) :
    Descend E B c l := by
  intro d j a z g v row prev wf prog formed C s u env
  have ez := guardAtDigit ok row
  subst z
  obtain ⟨e,q,rfl,rfl,ws,wt,carry⟩ := h d j a g v row prev wf prog formed C s u env
  refine ⟨d,add d (num 3),natZ d (S d),e,guardAt d,q,rfl,rfl,ws,wt,?_⟩
  intro t i r k w fs ft fc hi hr hk hw
  have hy : num 0 ≠ add d (num 3) :=
    Change.diff (lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 3)) (le_add_left _ _))
  obtain ⟨eq,_,cmp⟩ := Change.opened (lt_succ_self d) hy hi hk
  refine ⟨cmp.1,?_⟩
  rw [eq]
  exact carry t r w fs ft fc hr hw

#check LiftEnv.descend
#print axioms LiftEnv.descend
end LTF.B.FromTape.Witness
