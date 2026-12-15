import LTF.B.FromTape.Slots
import LTF.B.FromTape.TranslateRows

/-! The zero and successor leaves of a value graph. Before passing
arguments to a localized predicate, change its bound name 7 to one
that is disjoint from the actual arguments. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (equal member negS impS andS exS allS Change)
open LTF.B.FromTape.Syntax (Formed)
open Translate (loc high localZero)
open Translate.Graph (emptyZ succZ)
open Pad (Both same)
variable {M : Type} [Ops M] [IsPA M] {x y a b i j u v r s : M}

private theorem noOldName (e : x ≠ y) (p : Change x y i u) : u ≠ x := by
  rcases p with ⟨_,rfl⟩|⟨h,rfl⟩
  · exact e.symm
  · exact h

private theorem freeUnder (p : ChangeNames x y a b) : FreshFor x (allS y b) := by
  by_cases e : x = y
  · subst y
    exact Bound.free _ _
  obtain ⟨R,⟨dr,step⟩,r⟩ := p
  refine Absence.noFree (x := x) (A := fun n => n = allS y b ∨ ∃ m, R m n)
    ⟨by definable,?_⟩ (.inl rfl)
  rintro n (rfl|⟨m,g⟩)
  · exact .inr (.inr (.inr ⟨y,b,rfl,.inr (.inr ⟨a,r⟩)⟩))
  rcases step m n g with ⟨i,j,u,v,hi,hj,h⟩|⟨i,j,_,k,h⟩|
    ⟨i,j,u,v,_,k,h,s⟩|⟨i,u,v,_,k,h⟩
  · exact .inl ⟨u,v,h.imp And.right And.right,noOldName e hi,noOldName e hj⟩
  · exact .inr (.inl ⟨j,k,.inr ⟨i,h⟩⟩)
  · exact .inr (.inr (.inl ⟨u,v,k,.inr ⟨i,h⟩,.inr ⟨j,s⟩⟩))
  · exact .inr (.inr (.inr ⟨i,v,k,h.imp And.left (fun w => .inr ⟨u,w.2.1⟩)⟩))

theorem ChangeNames.alphaAll (p : ChangeNames x y a b) (q : ChangeNames y x b a)
    (wa : Formed a) (wb : Formed b) : Both (allS x a) (allS y b) :=
  ⟨(p.rename.specialize wa wb).bindAfter (freeUnder q),
   (q.rename.specialize wb wa).bindAfter (freeUnder p)⟩

namespace Slots

private theorem hit (x y : M) : Change x y x y := .inl ⟨rfl,rfl⟩
private theorem stay (y : M) (e : i ≠ x) : Change x y i i := .inr ⟨e,rfl⟩
private theorem diff {i j : Nat} (e : i ≠ j) : (num i : M) ≠ num j :=
  fun h => e (num_inj.mp h)

theorem emptyAlpha (hr : r ≠ x) (hs : s ≠ x) :
    Both (emptyZ x r) (emptyZ x s) :=
  (ChangeNames.memF (hit r s) (stay s hr.symm)).neg.alphaAll
    (ChangeNames.memF (hit s r) (stay r hs.symm)).neg
    (Syntax.neg (Syntax.memF r x)) (Syntax.neg (Syntax.memF s x))

private theorem emptyCode : (num (B.nm 0 0).code : M) = emptyZ (num 0) (num 7) := by
  rw [← ZFAx.structural_num,numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0] <;> rfl

theorem zero (hx : num 0 ≠ x) (hr : r ≠ x) :
    Both (emptyZ x r) (localZero x) := by
  have h : S x ≠ x := by
    intro e
    have u := lt_succ_self x
    rw [e] at u
    exact lt_irrefl _ u
  have h₀ : S x ≠ num 0 := fun e => not_lt_zero x (e ▸ lt_succ_self x)
  have a := emptyAlpha hr h
  have p : ChangeNames (num 0) x (emptyZ (num 0) (S x)) (emptyZ x (S x)) :=
    (ChangeNames.memF (stay x h₀) (hit (num 0) x)).neg.all h₀ (fun e => (h e).elim)
  have f (u : M) : Formed (emptyZ u (S x)) := Syntax.all _ (Syntax.neg (Syntax.memF _ _))
  have b := p.localize hx (f _) (f _)
  have c := emptyAlpha h₀ (diff (i := 7) (j := 0) (by decide))
  unfold localZero
  rw [emptyCode]
  exact chain a (chain b (underLoc 0 x c))

theorem zeroValue (j : M) : Both (Translate.emptyAt (high j)) (localZero (high j)) := by
  refine zero (r := S (high j)) (outside j).1 ?_
  intro e
  have h := lt_succ_self (high j)
  rw [e] at h
  exact lt_irrefl _ h

private def stepBody (r x y : M) :=
  Source.iffS (member r y) (Source.orS (member r x) (equal r x))

private theorem stepForm (r x y : M) : Formed (stepBody r x y) :=
  Syntax.equiv (Syntax.memF _ _) (Syntax.imp (Syntax.neg (Syntax.memF _ _)) (Syntax.eqF _ _))

private theorem stepChange (f : Change a b r s) (g : Change a b x u) (h : Change a b y v) :
    ChangeNames a b (stepBody r x y) (stepBody s u v) := by
  have p := ChangeNames.memF f h
  have q := (ChangeNames.memF f g).neg.imp (ChangeNames.eqF f g)
  exact (p.imp q).conj (q.imp p)

theorem succAlpha (hr : r ≠ x) (hr' : r ≠ y) (hs : s ≠ x) (hs' : s ≠ y) :
    Both (succZ x y r) (succZ x y s) :=
  (stepChange (hit r s) (stay s hr.symm) (stay s hr'.symm)).alphaAll
    (stepChange (hit s r) (stay r hs.symm) (stay r hs'.symm))
    (stepForm _ _ _) (stepForm _ _ _)

private theorem stepCode : (num (B.succAt 0 1).code : M) =
    succZ (num 0) (num 1) (num 7) := by
  rw [← ZFAx.structural_num,numeral 6,numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0] <;> rfl

theorem successor (hx : Outside x) (hy : Outside y) (hr : r ≠ x) (hr' : r ≠ y) :
    Both (succZ x y r) (loc 0 x (loc 1 y (num (B.succAt 0 1).code))) := by
  let k := pair (pair x y) (pair (num 0) (num 1))
  have above {z : M} (h : lt z k) : k ≠ z := fun e => lt_irrefl z (e ▸ h)
  have kx : k ≠ x := above (lt_trans (fst_lt_pair _ _) (fst_lt_pair _ _))
  have ky : k ≠ y := above (lt_trans (snd_lt_pair _ _) (fst_lt_pair _ _))
  have k₀ : k ≠ num 0 := above (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _))
  have k₁ : k ≠ num 1 := above (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
  have p : ChangeNames (num 0) x (succZ (num 0) (num 1) k) (succZ x (num 1) k) :=
    (stepChange (stay x k₀) (hit (num 0) x) (stay x (diff (i := 1) (j := 0) (by decide)))).all
      k₀ (fun e => (kx e).elim)
  have q : ChangeNames (num 1) y (succZ x (num 1) k) (succZ x y k) :=
    (stepChange (stay y k₁) (stay y hx.2.1.symm) (hit (num 1) y)).all
      k₁ (fun e => (ky e).elim)
  have f (u v : M) : Formed (succZ u v k) := Syntax.all _ (stepForm _ _ _)
  have eq := two hx hy (f _ _) (f _ _) (f _ _) p q
  have last := succAlpha k₀ k₁ (diff (i := 7) (j := 0) (by decide))
    (diff (i := 7) (j := 1) (by decide))
  rw [stepCode]
  exact chain (succAlpha hr hr' kx ky) (chain eq (underLoc 0 x (underLoc 1 y last)))

theorem nextAt (j m : M) (wa : Formed a) (hr : r ≠ high j) (hr' : r ≠ high m) :
    Both (exS (high j) (andS a (succZ (high j) (high m) r))) (Translate.nextAt j (high m) a) :=
  Pad.Both.ex _ ((same wa).conj (successor (outside j) (outside m) hr hr'))

#check zeroValue
#print axioms zeroValue
#check nextAt
#print axioms nextAt
end Slots
end LTF.B.FromTape
