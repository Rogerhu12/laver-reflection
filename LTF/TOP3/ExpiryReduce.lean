import LTF.TOP3.ExpiryCopy
import LTF.TOP3.ExpiryRoom

/-! The induction parameter is the remaining allowance. The layer
bound on a member follows from the two-place gap in the transported
upper marker. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {E W V a r c l : M}
variable {A B : Tri M} {F : Tri M → Tri M}

open Relative (Family)
variable (g : Graded P raw rank s)

def Reduced (p : Env.Finite P b) (raw : Tri M) (rank : M → M) (n : M) :=
  ∀ E U x, allowance s E U = n → Tree p raw rank (S E) U x →
    ∃ z, Tree p raw rank (S E) U z ∧ Mirror p raw rank (S E) x z ∧ le (rank z) n

include g in
theorem reducedDef (p : Env.Finite P b) : Definable (Reduced p raw rank) := by
  have low (z n : M) : le (rank z) n ↔ ∃ i, rank z = i ∧ le i n :=
    ⟨fun e => ⟨_,rfl,e⟩,by rintro ⟨_,rfl,e⟩; exact e⟩
  unfold Definable Reduced
  simp only [low]
  unfold le S
  repeat' first
    | apply app₄ (R := fun s E U y => allowance s E U = y) allowanceDef
    | apply app₂ (R := fun x z => rank x = z) g.grades.graph
    | apply (treeDef g p).dp
    | apply (mirrorDef g p).dp
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem copyAt (f : Family P E J) (l : le U E) (sm : lt E s)
    (a : Below T (Tree p raw rank) J E U)
    (e : allowance s E U = S n)
    (step : ∀ i, lt i (S n) → Reduced p raw rank i)
    (hit : J j x) :
    ∃ z, copies p raw rank J E U n j z ∧ Mirror p raw rank (T.action j E) x z := by
  obtain ⟨W,t,o⟩ := a j x hit
  have pos := lt_of_le_of_lt (zero_le _) o.unpack.2.1
  obtain ⟨V,eq⟩ := pos_is_succ pos
  have k := (allowanceChild j sm l (f.small hit).2.1 eq.symm t).2
  rw [e] at k
  rw [eq] at o
  obtain ⟨z,r,m,b⟩ := step _ k V W x rfl o
  rw [← eq] at r m
  exact ⟨z,⟨le_trans b (lt_succ.mp k),x,W,hit,t,r,m⟩,m⟩

include g in
theorem buildCopy (p : Env.Finite P b) (f : Family P E J) (l : le U E)
    (base : le h E) (sm : lt (S E) s)
    (e : allowance s E U = S n) :
    ∃ z, rank z = S n ∧ Tree p raw rank (S E) U z ∧
      Delivered P raw E (copies p raw rank J E U n) z := by
  have top := allowanceTop (lt_trans (lt_succ_self _) sm) l
  rw [e] at top
  have a := copyFamily g p f l n
  obtain ⟨z,r,v⟩ := g.answer n E (lt_of_lt_of_le (lt_succ_self _) top)
    base sm _ a (fun _ _ t => t.1)
  refine ⟨z,r,treeRow g p l base a v ?_,v⟩
  rintro j y ⟨_,_,W,_,t,o,_⟩
  exact ⟨W,t,o⟩

#print axioms copyAt
#print axioms buildCopy
end LTF.TOP3.Command.Heredity.Expiry
