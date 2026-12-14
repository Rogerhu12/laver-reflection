import LTF.TOP3.OrbitPoints

/-! Prefix tests on tuples in one PA model. Rejection costs exactly
one additional column coordinate. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X : Type} [Ops M] [IsPA M] {s t h H l r j : M} {T : Table s t}
variable {P : Slots T h X} {C D : M → M} {x : X}

structure Prefix (P : Slots T h X) (r : M) where
  holds : X → (M → M) → Prop
  move : ∀ {C x j}, Front s h r C → P.ok (C (num 0)) x → Row T h j →
    lt (T.action j (C r)) s → holds x C → holds (P.push j x) (image T j C)
  raise : ∀ {C D x}, Front s h r C → Front s h r D → P.ok (C (num 0)) x →
    (∀ i, lt i r → C i = D i) → le (C r) (D r) → holds x C → holds x D

namespace Prefix
variable (A : Prefix P r)

theorem congr (a : Front s h r C) (b : Front s h r D) (e : P.ok (C (num 0)) x)
    (same : ∀ i, le i r → C i = D i) (yes : A.holds x C) : A.holds x D :=
  A.raise a b e (fun i hi => same i (le_of_lt hi)) (.inr (same _ (le_refl _))) yes

def both (A B : Prefix P r) : Prefix P r where
  holds x C := A.holds x C ∧ B.holds x C
  move f e a k p := ⟨A.move f e a k p.1,B.move f e a k p.2⟩
  raise f g e a k p := ⟨A.raise f g e a k p.1,B.raise f g e a k p.2⟩

def weaken (hr : le r H) : Prefix P H where
  holds := A.holds
  move f e a k := A.move (f.cut hr) e a ((f.map k).bound hr)
  raise f g e eq z := by
    rcases hr with lt|rfl
    · exact A.congr (f.cut (le_of_lt lt)) (g.cut (le_of_lt lt)) e
        (fun i hi => eq i (lt_of_le_of_lt hi lt))
    · exact A.raise f g e eq z

theorem along (hr : le r H) (edge : Edge T h H C D) (e : P.ok (C (num 0)) x)
    (yes : A.holds x C) : A.holds x D := by
  rcases zero_or_succ r with rfl|⟨i,rfl⟩
  · exact A.raise (edge.src.cut hr) (edge.dst.cut hr) e
      (fun k hi => (not_lt_zero k hi).elim) (le_of_lt (edge.before hr hr)) yes
  have a := lt_of_lt_of_le (lt_succ_self i) hr
  obtain ⟨q,w⟩ := edge.atPos i a
  have row : Row T h q :=
    ⟨w.row.small,fun k b => w.row.fix _ (lt_of_lt_of_le b edge.src.start)⟩
  have lim : le (T.action q (C (S i))) (D (S i)) :=
    le_trans (T.act_mono (le_of_lt (edge.before hr (le_of_lt a)))) w.guard
  have small := lt_of_le_of_lt lim (edge.dst.bound hr)
  have u := A.move (edge.src.cut hr) e row small yes
  rw [P.fixed e w.row] at u
  have f := (edge.src.cut hr).map small
  have ok : P.ok (image T q C (num 0)) x := by
    change P.ok (T.action q (C (num 0))) x
    rw [w.agree _ (zero_le _)]
    exact P.extend e (le_of_lt (edge.before (zero_le _) (zero_le _)))
      (edge.dst.bound (zero_le _))
  exact A.raise f (edge.dst.cut hr) ok (fun k b => w.agree k (lt_succ.mp b)) lim u

def test (L : Series T h H l) (hr : le r H) : Test (Point.frame L P) where
  holds w := A.holds w.arg w.col
  stable := by
    intro n w v e yes
    change Point.Step n w v at e
    rw [e.2.1]
    rcases zero_le n with positive|z
    · exact A.along hr (Point.forward e positive) w.valid yes
    · rw [← z] at e
      rwa [← Point.same e]
  cov := by
    intro w v f yes
    obtain ⟨j,row,col,arg⟩ := f
    have b := v.front.bound hr
    rw [col] at b
    rw [col,arg]
    exact A.move (w.front.cut hr) w.valid row b yes

def deny : Prefix P (S r) where
  holds x C := ∀ j, Row T h j → lt (T.action j (C (S r))) s →
    ¬ A.holds (P.push j x) (image T j C)
  move := by
    intro C x j f e a k no q b m yes
    obtain ⟨p,comp⟩ := compose T q j
    have lim : lt (T.action p (C (S r))) s := by rw [comp.action]; exact m
    apply no p (comp.row b a) lim
    rw [comp.image_eq,← P.mul e b a comp ((f.map lim).bound (zero_le _))]
    exact yes
  raise := by
    intro C D x f g e eq z no j hj k yes
    have small := lt_of_le_of_lt (T.act_mono z) k
    have fd := (g.map k).cut (le_of_lt (lt_succ_self r))
    have fc := (f.map small).cut (le_of_lt (lt_succ_self r))
    have ok : P.ok (image T j D (num 0)) (P.push j x) :=
      P.valid (by rw [← eq _ (zero_lt_succ _)]; exact e) hj (fd.bound (zero_le _))
    apply no j hj small
    exact A.congr fd fc ok (fun i b => congrArg (T.action j) (eq i (lt_succ.mpr b)).symm) yes

theorem clash (f : Front s h (S r) C) (e : P.ok (C (num 0)) x)
    (yes : A.holds x C) (no : A.deny.holds x C) : False := by
  have small : lt (T.action (num 0) (C (S r))) s := by
    rw [T.atZero (le_of_lt f.top)]
    exact f.top
  apply no _ (Row.zero T f.base) small
  rw [P.unit e]
  have g := f.cut (le_of_lt (lt_succ_self r))
  exact A.congr g ((f.map small).cut (le_of_lt (lt_succ_self _))) e
    (fun _ hi => (T.atZero (le_of_lt (g.bound hi))).symm) yes

end Prefix
#print axioms Prefix.clash
end LTF.TOP3.Command
