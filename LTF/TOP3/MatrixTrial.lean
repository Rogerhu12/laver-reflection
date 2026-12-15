import LTF.TOP3.MatrixBook
import LTF.TOP3.AgeActual
import LTF.TOP3.SyntaxReady
import LTF.TOP3.SyntaxSelected

/-! The table of all signs and the age interval are produced at
the height and count in the selected trial itself. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


open Laver.Arith
open LTF.I.References (Checked)
open Relative (Scale Look spanSize)
open Heredity (Rows Graded)
open LTF.TOP3.Command.Syntax (limit peak payment count)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b} {X q : M}

noncomputable abbrev ceiling (d : M) := spanSize (S (limit d))

noncomputable abbrev stages (d : M) := count (add (peak d) (peak d))

noncomputable abbrev fullTime (d : M) :=
  add (stages d) (payment (stages d) (stages d) (stages d))

noncomputable abbrev state (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  Joint L (Env.slots p d) (Stack.frame (limit d) (S (peak d)))

noncomputable abbrev walk (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  frame L (Env.slots p d) (Stack.frame (limit d) (S (peak d)))

theorem height (ok : Checked d q) (f : le (num 9) (peak d))
    (high : lt (add d (num 323)) H) :
    le (add (ceiling d) (S (S (peak d)))) H := by
  have a := Syntax.reserveHeight ok f
  have e : ceiling d = S (S (S (add (limit d) (limit d)))) := by
    rw [ceiling,Relative.spanSucc,spanSize]
  rw [add_succ,e]
  exact succ_le_of_lt (lt_of_le_of_lt a high)

theorem duration (ok : Checked d q) (f : le (num 9) (peak d)) :
    Stack.Ready (limit d) (S (peak d)) (fullTime d) ∧ le (fullTime d) d :=
  ⟨Syntax.stackReady f rfl (le_refl _) (le_refl _) (le_refl _),
    Syntax.fitsTime ok f rfl (le_refl _) (le_refl _) (le_refl _)⟩

def Route (L : Series T h H l) (p : Env.Finite P b) (d : M) :=
  ∃ w z : state L p d, (walk L p d).Step (fullTime d) w z ∧
    w.1.time = num 0 ∧ Stack.Blank (limit d) (S (peak d)) w.2.val ∧
    (∀ i, lt i d → Env.At d b w.1.arg i (Names.beta (num 0))) ∧
    ∀ k, le k H → w.1.col k = L.col (num 0) k

theorem route (L : Series T h H l) (p : Env.Finite P b) (ok : Checked d q)
    (f : le (num 9) (peak d)) (h : le d l)
    (o : P.ok (L.col (num 0) (num 0)) (Names.beta (num 0))) :
    Route L p d := by
  obtain ⟨⟨x,y,bl,u,v,e⟩,t⟩ := duration ok f
  obtain ⟨a,g,k⟩ := Env.seed p d o
  obtain ⟨w,z,path,atZero,init,cols⟩ := Point.start L (Env.slots p d) g (le_trans t h)
  exact ⟨(w,⟨x,u⟩),(z,⟨y,v⟩),⟨path,e⟩,atZero,bl,by
    change ∀ i, lt i d → Env.At d b w.arg i (Names.beta (num 0))
    rw [init]
    exact k,cols⟩

def Written (L : Series T h H l) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (d : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧ Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d

theorem filled (C : Chain T h H l X) (p : Env.Finite P b) (E : Rows P raw) (A : Look P raw)
    (ok : Checked d q) (f : le (num 9) (peak d)) (high : lt (add d (num 323)) H) :
    Written C.series p E A d := by
  have width := height ok f high
  have lim : lt (spanSize (S (limit d))) H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (zero_lt_succ _)) width
  obtain ⟨J,a⟩ := Relative.Stages.produce C p E A lim
  obtain ⟨U,e⟩ := book a
  obtain ⟨B,v,g⟩ := Book.write p e width
  exact ⟨J,U,B,v,e,g⟩

#print axioms duration
#print axioms route
#print axioms filled
end LTF.TOP3.Command.Age.Matrix
