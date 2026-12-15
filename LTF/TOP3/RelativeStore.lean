import LTF.TOP3.RelativeSlots
import LTF.TOP3.RelativeUpdate

/-! An existing code is usable at the first coordinate following
its support, including after transport. No new tuple is selected
when the formula is read. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X r R d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {F G D : M → M} {A : Prefix P r} {U : M → Prop}

variable {p : Env.Finite P b} {J : M → M → Prop}

theorem Family.live (p : Env.Finite P b) (a : Family P (F H) J)
    (u : Code s b (F H) y J) (old : Front s h H F) (w : Row T h j)
    (g : Edge T h H (image T j F) G) :
    (slots p).ok (G (num 0)) ((slots p).push j y) := by
  have lb := le_trans old.start (old.mono (zero_le _) (le_refl _))
  exact ⟨le_of_lt (g.dst.bound (zero_le _)),_,_,
    le_trans lb (T.act_ge (le_of_lt old.top) j),g.sep,a.shift w,a.transported p u w⟩

theorem Family.visit (p : Env.Finite P b) (a : Family P (F H) J)
    (u : Code s b (F H) y J) (w : Return T h H R j q k F G)
    (hr : le R H) :
    mem p ((slots p).push q ((slots p).push j y)) x ↔ J k x := by
  have z := w.small hr
  rw [w.comp.action] at z
  exact ((a.shift w.prior).observed p (a.transported p u w.prior) w.row z).trans
    (shiftedAt a w.row w.prior w.comp)

theorem Family.screen (a : Family P (F H) J) (R : M → M → Prop)
    (u : Definable₂ R)
    (agree : ∀ {j k x}, Row T h j → Row T h k →
      (∀ n, le n (F H) → T.action j n = T.action k n) → R j x → R k x)
    (push : ∀ {j q k x}, Row T h q → Compose T q j k → lt (T.action k (F H)) s →
      R j x → R k (P.push q x)) :
    Family P (F H) (fun j x => R j x ∧ J j x) where
  defin := dp_and u a.defin
  small b := a.small b.2
  congr c f e b := ⟨agree c f e b.1,a.congr c f e b.2⟩
  move c f e b := ⟨push c f e b.1,a.move c f e b.2⟩

def Refused (p : Env.Finite P b) (G : M → M) (y x : M) :=
  ∀ q, Row T h q → lt (T.action q (G (num 2))) s →
    ¬ mem p ((slots p).push q y) (P.push q x)

theorem Return.replies (w : Return T h H R j q k F G)
    (a : Family P (F H) J) (u : Code s b (F H) y J)
    (hr : le R H) (mark : le (num 2) R)
    (fixed : P.push q x = x) (yes : J k x) :
    ¬ Refused p G ((slots p).push j y) x := by
  intro no
  apply no q w.row (lt_of_le_of_lt (T.act_mono (w.edge.dst.mono mark hr)) w.low)
  rw [fixed]
  exact (a.visit p u w hr).mpr yes

#print axioms Return.replies
end LTF.TOP3.Command.Relative
