import LTF.TOP3.LookMatch
import LTF.TOP3.RelativeScale

/-! Replacing either argument commutes with rejection. The two
images are taken on the same row and the same prefix. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}
open Relative (Seen Scale spanSize spanStep spanStart)
variable {H L N : M} {Srs : Series T h H L}

def Agrees (g : Graded P raw rank m) (p : Env.Finite P b)
    (Srs : Series T h H L) (A : Relation (slots g p) r) :=
  ∀ ⦃C x y i k⦄, le r H → Seen Srs r C → Linked g p (C (num 0)) x y →
    Linked g p (C (num 0)) i k → (A.holds (x,i) C ↔ A.holds (y,k) C)

variable {A B : Relation (slots g p) r}

theorem Agrees.deny (a : Agrees g p Srs A) : Agrees g p Srs A.deny := by
  intro C x y i k hi seen e t
  have low := le_of_lt (lt_succ_self r)
  have f := seen.front hi
  have q (j : M) (w : Row T h j) (lim : lt (T.action j (C (S r))) s) :=
    a (le_trans low hi) ((seen.map w lim).cut hi low)
      (e.act w ((f.map lim).bound (zero_le _))) (t.act w ((f.map lim).bound (zero_le _)))
  exact ⟨fun z j w lim hit => z j w lim ((q j w lim).mpr hit),
    fun z j w lim hit => z j w lim ((q j w lim).mp hit)⟩

theorem Agrees.both (a : Agrees g p Srs A) (d : Agrees g p Srs B) :
    Agrees g p Srs (A.both B) := by
  intro C x y i k hi f e t
  exact and_congr (a hi f e t) (d hi f e t)

theorem Agrees.weaken (a : Agrees g p Srs A) (w : le r l) :
    Agrees g p Srs (A.weaken w) := by
  intro C x y i k hi f e t
  exact a (le_trans w hi) (f.cut hi w) e t

theorem agreesStart (K : Look (slots g p) raw) : Agrees g p Srs K.initial := by
  apply Agrees.deny
  intro C x y i k hi f e t
  exact or_congr (Linked.gap K e t (f.front hi).base) (Linked.gap K t e (f.front hi).base)

#print axioms Agrees.deny
#print axioms agreesStart
end LTF.TOP3.Command.Heredity.Expiry
