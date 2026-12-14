import LTF.TOP3.MatrixOpposite

/-! The numerical contest and the two-world condition are
equivalent at each original code below the tape bound. -/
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


def Tested (L : Series T h H l) (p : Env.Finite P b) (K B v d : M)
    (U : M → M → Prop) (n a : M) :=
  Contest L p K (S (peak d)) B v d U n a (Rank.yes a) (Rank.no a)

theorem testedDef (c : Chain T h H l X) (p : Env.Finite P b) (K B v d : M)
    (g : Definable₂ U) : Definable₂ (Tested c.series p K B v d U) := by
  let Y := Contest c.series p K (S (peak d)) B v d U
  have e : Tested c.series p K B v d U = fun n a =>
      ∀ r s, Rank.Graph a r s → Y n a r s := by
    funext n a
    apply propext
    constructor
    · intro f i j q
      obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value a) q
      exact f
    exact fun f => f _ _ (Rank.value a)
  rw [e]
  have f : Definable₄ Y := contestDef c p K (S (peak d)) B v d g
  unfold Definable₂
  repeat' first
    | apply app₄ f
    | apply Rank.dpGraph
    | apply dp_all
    | apply dp_imp
    | apply dt_var

theorem Book.tested (book : Book J U)
    (g : Lines L (edit p d) (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (hi : le (add (spanSize (S K)) (S (S (peak d)))) H)
    (l : lt a d) :
    ClosesAt J p d B v n a ↔ Tested L p K B v d U n a := by
  have q := le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) (spanSize (S K))) hi
  constructor
  · intro close x i r e f k ticket ok link same yes no
    obtain ⟨w,w',address,path⟩ := ticket.realize
    have cross := (book.cross (w := w) (k := k) address (by
      unfold Index
      rw [address.1]
      exact link) ok).mp same
    obtain ⟨age,t,row,col,y⟩ := address
    obtain ⟨ti,tr,te⟩ := addr_inj y
    subst i r e
    have valid : (slots p d).ok (w.1.col (num 0)) f := by
      rw [col]
      exact ok.2.2.2
    let z : Point L (slots p d) := ⟨w.1.col,w.1.time,f,w.1.bound,w.1.src,w.1.front,valid⟩
    rw [← age] at yes no link
    exact close w (z,w.2) w' ⟨rfl,rfl,rfl,k,link,cross⟩ path
      ((g.sameRow w l (Rank.fits l) q row col).1.mpr yes)
      ((g.sameRow (z,w.2) l (Rank.fits l) q row col).2.mpr no)
  intro code w z w' same path yes no
  obtain ⟨time,col,age,k,link,cross⟩ := same
  obtain ⟨x,m,address,ticket⟩ := Ticket.start path
  obtain ⟨rfl,t,row,c,rfl⟩ := address
  have dz : z.1.col = image T t (L.col z.1.time) := by rw [← time,← col,c]
  have ok := z.1.active (le_refl _) row dz
  have bad := (g.sameRow z l (Rank.fits l) q row dz).2.mp no
  rw [← time] at ok
  rw [← time,← age] at bad
  have co : AtRow w w.2.val (addr w.1.time t w.1.arg) := ⟨rfl,t,row,c,rfl⟩
  exact code _ _ _ _ _ _ ticket ok link ((book.cross co link ok).mpr cross)
    ((g.sameRow w l (Rank.fits l) q row c).1.mp yes) bad

#print axioms testedDef
#print axioms Book.tested
end LTF.TOP3.Command.Age.Matrix