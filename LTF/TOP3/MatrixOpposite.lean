import LTF.TOP3.MatrixBindCost

/-! Equality at paired addresses is read from the existing book.
The second assignment is active on the first one's row. -/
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


def Cross (U : M → M → Prop) (d b i q k e f : M) :=
  ∀ n x y, At d b e n x → At d b f n y →
    U (S k) (addr i q (pair x y))

theorem Book.cross {e₁ : M} (book : Book J U) (a : AtRow w x (addr i r e₁))
    (link : Index w k) (ok : Active L (slots p d) H i r y) :
    Cross U d b i r k e₁ y ↔
      ∀ n t m, At d b w.1.arg n t → At d b y n m →
        (J.level (S k)).holds (t,m) w.1.col := by
  obtain ⟨_,q,row,col,c⟩ := a
  obtain ⟨ti,eq,ar⟩ := addr_inj c
  subst i r e₁
  have l := Scale.incLe (indexBound link)
  have f := w.1.active (J.low l) row col
  have u : Env.Good P d b (T.action q (L.col w.1.time (num 0))) w.1.arg := f.2.2.2
  have v : Env.Good P d b (T.action q (L.col w.1.time (num 0))) y := ok.2.2.2
  have eq (n t m : M) (h : At d b w.1.arg n t) (z : At d b y n m) :
      U (S k) (addr w.1.time q (pair t m)) ↔ (J.level (S k)).holds (t,m) w.1.col := by
    rw [col]
    exact book.read _ l ⟨f.1,f.2.1,f.2.2.1,u.ok h⟩ ⟨f.1,f.2.1,f.2.2.1,v.ok z⟩
  exact ⟨fun v n t m h g => (eq n t m h g).mp (v n t m h g),
    fun v n t m h g => (eq n t m h g).mpr (v n t m h g)⟩

def Contest (L : Series T h H l) (p : Env.Finite P b) (K j B v d : M)
    (U : M → M → Prop) (n a i₁ i₂ : M) :=
  ∀ x i r e f k, Ticket L (slots p d) K j n x (addr i r e) →
    Active L (slots p d) H i r f → Link (num 0) j x k → Cross U d b i r k e f →
    Earlier i₁ j (plus B v a) x (addr i r e) → ¬ Earlier i₂ j (minus B v a) x (addr i r f)

theorem contestDef (c : Chain T h H l X) (p : Env.Finite P b) (K j B v d : M)
    (g : Definable₂ U) :
    Definable₄ (Contest c.series p K j B v d U) := by
  unfold Definable₄ Contest Cross Earlier addr S
  repeat' first
    | apply dpTicket c (Env.liftFinite p d) K j
    | apply app₄ (activeDef c (Env.liftFinite p d))
    | apply app₄ Stack.linkDef
    | apply app₂ g
    | apply Env.dpAt
    | apply dpPlus
    | apply dpMinus
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_ex
    | apply dp_and
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

#print axioms Book.cross
#print axioms contestDef
end LTF.TOP3.Command.Age.Matrix