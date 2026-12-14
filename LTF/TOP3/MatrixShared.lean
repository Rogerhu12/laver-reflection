import LTF.TOP3.MatrixJoint

/-! Any continuation of the first assignment determines a row.
Use it on both assignments, including the last-coordinate increase.
Only then reduce the comparison index at the new age. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {r : M}


open LTF.TOP3.Command.Syntax (peak)
open Relative (Scale Look spanSize spanLe Trace)
open Env (At)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' z' : StateAt L (slots p d) K j}


private theorem spanOf (q : le (add R j) H) (h : Further R w w') :
    Span (slots p d) (add R j) w.1.arg w.1.col w'.1.arg w'.1.col := by
  have h₀ := w.1.front.cut q
  let test : Prefix (slots p d) (add R j) :=
    { holds := Span (slots p d) (add R j) w.1.arg w.1.col
      move := fun _ _ row top v => v.push h₀ w.1.valid row top
      raise := fun _ _ _ eq end₀ v => v.raise eq end₀ }
  exact h.2 test (Span.refl h₀ w.1.valid)

private theorem shareAt {i : M} (a : Joint J p d j w z)
    (q : le (add (spanSize (S K)) j) H)
    (t : Further (spanSize (S K)) w w') (r : Row T h i)
    (u : (slots p d).push i w.1.arg = w'.1.arg)
    (eq : ∀ k, lt k (add (spanSize (S K)) j) → T.action i (w.1.col k) = w'.1.col k)
    (low : le (T.action i (w.1.col (add (spanSize (S K)) j)))
      (w'.1.col (add (spanSize (S K)) j))) :
    ∃ z', Joint J p d j w' z' ∧ Further (spanSize (S K)) z z' := by
  let m := add (spanSize (S K)) j
  have f := w.1.front.cut q
  have g := w'.1.front.cut q
  have top := lt_of_le_of_lt low g.top
  have l : lt (num 0) m :=
    lt_of_lt_of_le (zero_lt_succ _) (le_add_right ..)
  have move {x : M} (v : P.ok (w.1.col (num 0)) x) :
      P.ok (w'.1.col (num 0)) (P.push i x) := by
    rw [← eq _ l]
    exact P.valid v r ((f.map top).bound (zero_le _))
  obtain ⟨_,col,age,k,link,same⟩ := a
  have good := z.1.valid
  rw [← col] at good
  have pushed := (slots p d).valid good r ((f.map top).bound (zero_le _))
  change (slots p d).ok (T.action i (w.1.col (num 0))) _ at pushed
  rw [eq _ l] at pushed
  let y : Point L (slots p d) :=
    ⟨w'.1.col,w'.1.time,(slots p d).push i z.1.arg,w'.1.bound,w'.1.src,w'.1.front,pushed⟩
  obtain ⟨k',link'⟩ := Stack.link (zero_le _) w'.2.property
  have bnd := Scale.incLe (indexBound link)
  have rel := Stack.pushZero.mp (link.push link' w.2.property w'.2.property t.1)
  refine ⟨(y,w'.2),⟨rfl,rfl,rfl,k',link',?_⟩,?_,?_⟩
  · intro n x y₀ h₁ h₂
    rw [← u] at h₁
    obtain ⟨_,_,x',hx,rfl⟩ := ((Env.acts p d i w.1.arg).2 n x).mp h₁
    obtain ⟨_,_,y',hy,rfl⟩ := ((Env.acts p d i z.1.arg).2 n y₀).mp h₂
    have a₀ : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
    have b₀ : Env.Good P d b (w.1.col (num 0)) z.1.arg := good
    have v := a₀.ok hx
    have s := b₀.ok hy
    let F := (J.level (S k)).weaken (le_trans (spanLe bnd) (le_add_right _ j))
    have hit := F.move (x := (x',y')) f ⟨v,s⟩ r top (same n x' y' hx hy)
    have now := F.raise (x := (P.push i x',P.push i y')) (f.map top) g
      ⟨P.valid v r ((f.map top).bound (zero_le _)),P.valid s r ((f.map top).bound (zero_le _))⟩
      eq low hit
    exact J.restrict bnd (Scale.incLe rel) (sight (w := w') (J.low bnd)) (move v) (move s) now
  · change Stack.Push j z.2.val w'.2.val
    rw [← age]
    exact t.1
  intro F e
  have path : Span (slots p d) m z.1.arg z.1.col y.arg y.col := by
    rw [← col]
    exact ⟨i,r,rfl,eq,low⟩
  exact path.pass (z.1.front.cut q) g z.1.valid F e

theorem Joint.share (a : Joint J p d j w z)
    (q : le (add (spanSize (S K)) j) H) (t : Further (spanSize (S K)) w w') :
    ∃ z', Joint J p d j w' z' ∧ Further (spanSize (S K)) z z' := by
  obtain ⟨i,r,u,e,l⟩ := spanOf q t
  exact shareAt a q t r u e l

#print axioms Joint.share
end LTF.TOP3.Command.Age.Matrix