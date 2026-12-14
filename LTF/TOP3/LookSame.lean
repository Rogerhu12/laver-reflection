import LTF.TOP3.LookAgree

/-! Both membership through a representative and equality by
comparison of rows preserve the invariant, with no loss of time. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}
open Relative (Seen Scale spanSize spanStep spanStart)
variable {H L N : M} {Srs : Series T h H L}

variable {A : Relation (slots g p) r}

theorem Agrees.through (a : Agrees g p Srs A) (R : Rows (slots g p) raw) :
    Agrees g p Srs (Relative.through R A) := by
  intro C x y i k hi f e t
  constructor
  · rintro ⟨z,u,q⟩
    obtain ⟨w,l,b⟩ := (t.now (f.front hi).base).1 _ u
    exact ⟨w,l,(a hi f e b).mp q⟩
  rintro ⟨w,l,q⟩
  obtain ⟨z,u,b⟩ := (t.now (f.front hi).base).2 _ l
  exact ⟨z,u,(a hi f e b).mpr q⟩

theorem Agrees.miss (a : Agrees g p Srs A) (hi : le (S r) H) (f : Seen Srs (S r) C)
    (e : Linked g p (C (num 0)) x y) (t : Linked g p (C (num 0)) i k) :
    Relative.miss A C x i ↔ Relative.miss A C y k := by
  have l := le_of_lt (lt_succ_self r)
  have low := f.cut hi l
  constructor
  · rintro ⟨z,o,j,b⟩
    exact ⟨z,o,(a (le_trans l hi) low (linkedSelf o) e).mp j,
      (a.deny hi f (linkedSelf o) t).mp b⟩
  rintro ⟨z,o,j,b⟩
  exact ⟨z,o,(a (le_trans l hi) low (linkedSelf o) e).mpr j,
    (a.deny hi f (linkedSelf o) t).mpr b⟩

theorem Agrees.same (a : Agrees g p Srs A) : Agrees g p Srs (Relative.same A) := by
  apply Agrees.deny
  intro C x y i k hi f e t
  exact or_congr (a.miss hi f e t) (a.miss hi f t e)

variable {R : Rows (slots g p) raw} {K : Look (slots g p) raw}

theorem agreesStep (J : Scale Srs R K N) (lo : le n N)
    (prev : ∀ i, lt i n → Agrees g p Srs (J.level i)) :
    Agrees g p Srs (J.level n) := by
  intro C x y i k hi f e t
  rw [J.law lo f e.left t.left,J.law lo f e.right t.right]
  apply and_congr (agreesStart K J.start (f.cut hi (spanStart n)) e t)
  have b (z : M) (u : lt z n) :=
    ((prev z u).through R).same (le_trans (spanStep u) hi) (f.cut hi (spanStep u)) e t
  exact ⟨fun h z u => (b z u).mp (h z u),fun h z u => (b z u).mpr (h z u)⟩

#print axioms Agrees.through
#print axioms Agrees.same
#print axioms agreesStep
end LTF.TOP3.Command.Heredity.Expiry
