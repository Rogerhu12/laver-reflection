import LTF.TOP3.ExpiryBound
import LTF.TOP3.ExpiryLaws
import LTF.TOP3.ExpiryBuild

/-! A single label represents all the entries over the moved
supports. It is available as soon as the successor of the original
support is admitted. -/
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

def Represents (g : Graded P raw rank s) (p : Env.Finite P b)
    (E : M) (J : M → M → Prop) (y : M) :=
  (slots g p).ok (S E) y ∧ ∀ j v, Row T h j → le (T.action j (S E)) v → lt v s →
    (∀ x, J j x → ∃ z, raw v z (P.push j y) ∧ Mirror p raw rank v x z) ∧
    (∀ z, raw v z (P.push j y) → ∃ x, J j x ∧ Mirror p raw rank v x z)

include g
theorem collect (a : Family P E J) (l : le U E) (base : le h E) (sm : lt (S E) s)
    (test : Below T (Tree p raw rank) J E U) :
    ∃ y, Represents g p E J y := by
  have small := lt_trans (lt_succ_self _) sm
  obtain ⟨n,eq⟩ := pos_is_succ (allowancePos small l)
  obtain ⟨y,r,v,new⟩ := buildCopy g p a l base sm eq
  refine ⟨y,⟨U,v⟩,?_⟩
  intro j u row b m
  have low := le_trans (T.act_mono (le_of_lt (lt_succ_self E))) b
  constructor
  · intro x hit
    obtain ⟨z,t,o⟩ := copyAt a l small test eq (fun i _ => reduced g p i) hit
    exact ⟨z,(new.2 _ _ _ row b m).mpr t,Mirror.raise g o low m⟩
  intro z hit
  obtain ⟨_,x,_,t,_,_,k⟩ := (new.2 _ _ _ row b m).mp hit
  exact ⟨x,t,Mirror.raise g k low m⟩

theorem collectLow (a : Family (slots g p) E J) (l : le (S (S u)) E)
    (base : le h E) (sm : lt (S E) s)
    (legalAt : ∀ j x, J j x → (slots g p).ok (T.action j u) x) :
    ∃ y, Represents g p E J y := by
  have f : Family P E J :=
    ⟨a.defin,fun t => ⟨(a.small t).1,(a.small t).2.1,oldOk g (a.small t).2.2⟩,
      a.congr,fun w c h t => a.move w c h t⟩
  apply collect g f l base sm
  intro j x hit
  obtain ⟨W,e⟩ := legalAt j x hit
  have t := (a.small hit).2.1
  have h1 := lt_of_le_of_lt (T.act_mono l) t
  have d := gap (T := T) (j := j) (W := u) (le_refl (S (S u))) h1
  have low := le_trans (le_of_lt (lt_succ_self (T.action j u)))
    (le_trans (le_of_lt (lt_succ_self _)) d)
  have w := succ_le_of_lt e.unpack.2.1
  exact ⟨W,le_trans (succ_le_of_lt (lt_of_le_of_lt w (lt_succ_self _)))
    (le_trans (le_of_lt (lt_succ_self _)) d),Tree.raise g e
      (le_trans low (T.act_mono l)) t⟩

#print axioms collectLow
end LTF.TOP3.Command.Heredity.Expiry
