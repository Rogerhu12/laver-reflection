import LTF.TOP3.MatrixRegister
import LTF.TOP3.MatrixImmediate
import LTF.TOP3.MatrixReuse

/-! An instance is tested by changing just the bound slot. The
witness uses the original column, time and full age stack. -/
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
open Relative (Scale Look spanSize)
open Heredity (Rows)
variable {E : Rows P raw} {A : Look P raw} {J : Scale L E A (S K)}
  {w z w' : StateAt L (slots p d) K (S (peak d))}


theorem keepAt (hi : le (add R (S (S (peak d)))) H)
    (low : lt a d) (f : Independent L p d K R B v i a)
    (k : Update (edit p d) i w z) :
    Positive B v a w ↔ Positive B v a z := by
  exact (f low).2.1.shown (wideOf hi low).1 (w := w) (z := z)
    k.1.1 k.1.2.1 (congrArg Subtype.val k.2) k.1.2.2

theorem distAt (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
    (hi : le (add R (S (S (peak d)))) H)
    (f : Leaves L (slots p d) (atomAt L raw U d b) K R d)
    (w : StateAt L (slots p d) K (S (peak d)))
    (low : lt (arrow (quant i (arrow a u)) (arrow a (quant i u))) d)
    (r : Independent L p d K R B v i a) :
    ¬ Negative B v (arrow (quant i (arrow a u)) (arrow a (quant i u))) w := by
  intro h
  obtain ⟨q,g'⟩ := (g.indicated hi w low).2.mp h
  obtain ⟨yes,no⟩ := (g.indicated hi w (argR low)).2.mp g'
  have l := argR (argR low)
  obtain ⟨z,k,t⟩ := (g.instanceAt w l (wideOf hi l)).mp no
  have hit := (keepAt hi (argL (argR low)) r k).mp yes
  have e := argL low
  exact g.noBoth hi f w e q ((g.instanceAt w e (wideOf hi e)).mpr
    ⟨z,k,(g.indicated hi z (subLow e)).2.mpr ⟨hit,t⟩⟩)

variable (g : Lines C.series (edit p d) (atomAt C.series raw U d b) K R B v d)
  (hi : le (add R (S (S (Syntax.peak d)))) H)
include g hi


theorem negativeRename (hx : lt x d) (hy : lt y d) (ha : lt a d) (hu : lt u d)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u)
    (w : StateAt C.series (slots p d) K (S (peak d))) (no : Negative B v u w) :
    ∃ z, Update (edit p d) x w z ∧ Rename d b x y z.1.arg w.1.arg ∧ Negative B v a z := by
  have rel := substitutedBy (C := C) g hi x y a ha wf safe u ((Run.substIff ..).mp sub) hu
  have t : Env.Good P d b (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨e,ok,k⟩ := Env.renamed p t hx hy
  let z : Point C.series (slots p d) := ⟨w.1.col,w.1.time,e,w.1.bound,w.1.src,w.1.front,ok⟩
  refine ⟨(z,w.2),⟨⟨rfl,rfl,k.1.symm⟩,rfl⟩,k,?_⟩
  unfold Negative at no
  rw [← rel.1.2] at no
  exact (rel.2.2.shown (wideOf hi ha).2 (w := (z,w.2)) (z := w) rfl rfl rfl k).mpr no

theorem instAt (f : Leaves C.series (slots p d) (atomAt C.series raw U d b) K R d)
    (w : StateAt C.series (slots p d) K (S (peak d)))
    (low : lt (arrow (quant x a) u) d) (hy : lt y d)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a u) :
    ¬ Negative B v (arrow (quant x a) u) w := by
  intro h
  obtain ⟨yes,no⟩ := (g.indicated hi w low).2.mp h
  have l := argL low
  obtain ⟨z,k,_,bad⟩ := negativeRename (C := C) g hi (varLow l) hy (subLow l) (argR low)
    wf safe sub w no
  exact g.noBoth hi f w l yes ((g.instanceAt w l (wideOf hi l)).mpr ⟨z,k,bad⟩)

#print axioms keepAt
#print axioms distAt
#print axioms instAt
end LTF.TOP3.Command.Age.Matrix