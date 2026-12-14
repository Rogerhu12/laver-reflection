import LTF.TOP3.MatrixSuccTest

/-! Comparing a putative successor with the old successor. The
literal witnesses in either direction give an update of the
positive universal formula at the same age. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}

open Syntax (peak)
open Names (omega holds succTest containsZero closedSucc naturalBody)
open Env (slots edit)
open Relative (Seen)
variable {w z w' z' : StateAt L (slots p d) K (S (peak d))}
  {g a₀ a₁ i₀ i₁ i₂ i₃ : M}


variable (o : Original P raw rank) (pos : lt (num 0) h) (book : Book J U)
  (f : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
include o pos book f hi

theorem succExtra (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Digit J w i n) (b' : Loaded p w j y)
    (yes : Positive B v (quant r (succTest i j r)) w)
    (m : Ground w i₀ g) (ok : Ok s (w.1.col (num 0)) (beta (S n)))
    (bad : J.Apart g w.1.col y (beta (S n)))
    (path : Trace L (S (S (S c))) w.1.col D) : False := by
  obtain ⟨x,h,no⟩ := bad
  obtain ⟨k,e⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨u,t,p₀⟩ := a.read e
  have f₀ : Loaded p w i u := t
  have l₀ := Scale.incLe (indexBound (w := w) e)
  have low := Scale.incLe (m.below e)
  have k₀ := Scale.incLe m.bound
  have part := J.restrict l₀ low (viewAt w (J.low l₀)) f₀.ok (o.first.mpr a.1).1 p₀
  obtain ⟨miss,ne⟩ := J.succMissing o pos k₀ (lt_succ_self _) path
    (E.member b'.ok h) f₀.ok a.1 ok part no
  obtain ⟨z,hz,rfl,age,arg⟩ := alongFixed (trimHigh hi) w path
  have lt' := le_of_lt (path.forward.before (zero_le _) (zero_le _))
  have hit := E.up b'.ok lt' (path.stop.bound (zero_le _)) h
  have a₁ : Loaded p z i u := by unfold Loaded; rwa [arg]
  have b₁ : Loaded p z j y := by unfold Loaded; rw [arg]; exact b'
  exact succTooLarge book f hi l ir jr a₁ b₁ (f.forwardPos hi l hz yes)
    (m.stay age.symm) hit miss ne

omit pos in
theorem succDeficit (l : lt (quant r (succTest i j r)) d)
    (ir : i ≠ r) (jr : j ≠ r) (a : Digit J w i n) (b' : Loaded p w j y)
    (yes : Positive B v (quant r (succTest i j r)) w)
    (m : Ground w i₀ g) (ok : Ok s (w.1.col (num 0)) (beta (S n)))
    (bad : J.Apart g w.1.col (beta (S n)) y)
    (path : Trace L (S c) w.1.col D) : False := by
  obtain ⟨x,h,no⟩ := bad
  obtain ⟨v,hv,rfl⟩ := (Relative.Look.betaEdge o ok).mp h
  obtain ⟨k,e⟩ := Stack.link (zero_le _) w.2.property
  obtain ⟨u,t,p₀⟩ := a.read e
  have f₀ : Loaded p w i u := t
  have l₀ := Scale.incLe (indexBound (w := w) e)
  have k₀ := le_trans (indexBound (w := w) e) (le_of_lt (lt_succ_self _))
  have xn := (o.first.mpr a.1).1
  have xv := E.member (o.first.mpr ok).1 h
  have back := J.symm l₀ (viewAt w (J.low l₀)) f₀.ok xn p₀
  rcases lt_succ.mp hv with h'|rfl
  · have hit : (J.mem k).holds (beta v,beta n) w.1.col :=
      (J.atBeta o a.1).mpr ⟨v,h',J.refl k₀ (viewAt w (J.low k₀)) xv⟩
    obtain ⟨q,G,row,t',r⟩ := J.rightArg l₀ (lt_succ_self k) path xv xn f₀.ok back hit
    obtain ⟨z,hz,rfl,age,go⟩ := follow (trimHigh hi) w row t'
    have e' : Index z k := by unfold Index; rw [age]; exact e
    have z₀ := t'.okAt xv row
    have d₀ := J.forbid (le_trans m.bound (le_of_lt (lt_succ_self _)))
    exact succTooSmall book f hi l ir jr (go _ _ f₀) (go _ _ b') (f.forwardPos hi l hz yes)
      (m.stay age.symm) e' (t'.keep z₀)
      (.inl (t'.retain (A := J.mem k) (J.low k₀) z₀ (t'.okAt f₀.ok row) r))
      (t'.retain (A := (J.mem g).deny) d₀ z₀ (t'.okAt b'.ok row)
        (t'.shift (A := (J.mem g).deny) path.start d₀ xv b'.ok row no))
  exact succTooSmall book f hi l ir jr f₀ b' yes m e xv (.inr back) no

#print axioms succExtra
#print axioms succDeficit
end LTF.TOP3.Command.Age.Matrix
