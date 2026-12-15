import LTF.TOP2.BranchDiagonal

/-!
# Rank membership from a one-sided bound

P is an arbitrary set of pairs. For each i up to t it only needs
to include every subset of any earlier column. It need not be a
function, and no column set, graph of values, or exact rank law is
part of this input.

Intersect all such bounds in the object language. To prove that the
intersection also satisfies the reverse implication, trim the given
bound to the pairs justified by one step from the intersection.
The trimmed relation is again a bound. This uses a single separation
instance and requires no induction on the ambient order.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop} {t P i x : α} {m : Nat}

def Bound (r : α → α → Prop) (t P : α) :=
  ∀ i, (r i t ∨ i = t) → ∀ j, r j i → ∀ x,
    (∀ y, r y x → Entry r P j y) → Entry r P i x

def Least (r : α → α → Prop) (t i x : α) :=
  ∀ P, Bound r t P → Entry r P i x

def Next (r : α → α → Prop) (t i x : α) :=
  ∃ j, r j i ∧ ∀ y, r y x → Least r t j y

def bound (a p : Fin m) : Scoped m :=
  let i := fresh m
  let j := fresh (m+1)
  let x := fresh (m+2)
  let y := fresh (m+3)
  univ (arr (atMost i (u a))
    (univ (arr (mem j (u i))
      (univ (arr (univ (arr (mem y (u x)) (entry (u (u₃ p)) (u₂ j) y)))
        (entry (u₃ p) (u₂ i) x))))))

def least (a i x : Fin m) : Scoped m :=
  univ (arr (bound (u a) (fresh m)) (entry (fresh m) (u i) (u x)))

def step (a i x : Fin m) : Scoped m :=
  let j := fresh m
  let y := fresh (m+1)
  existsF (conj (mem j (u i)) (univ (arr (mem y (u₂ x)) (least (u₂ a) (u j) y))))

def trim : Scoped 2 :=
  let i := u (fresh 2)
  let x := fresh 3
  existsF (existsF (conj (orderedPair (u₂ (0 : Fin 2)) i x)
    (step (u₂ (1 : Fin 2)) i x)))

variable {θ : Nat → α}

theorem holdsBound (a p : Fin m) :
    Holds r θ (bound a p).body ↔ Bound r (θ a) (θ p) := by
  simp only [bound,holds_univ,holds_arr,holds_atMost,AtMost,holds_mem,holds_entry,
    u₃,u₂,read_new,read_old,Bound]

theorem holdsLeast (a i x : Fin m) :
    Holds r θ (least a i x).body ↔ Least r (θ a) (θ i) (θ x) := by
  simp only [least,holds_univ,holds_arr,holdsBound,holds_entry,read_new,read_old,Least]

theorem holdsStep (a i x : Fin m) :
    Holds r θ (step a i x).body ↔ Next r (θ a) (θ i) (θ x) := by
  simp only [step,holds_ex,holds_conj,holds_mem,holds_univ,holds_arr,holdsLeast,
    u₂,read_new,read_old,Next]

private theorem holdsTrim :
    Holds r θ trim.body ↔ ∃ i x, Pair r (θ 0) i x ∧ Next r (θ 1) i x := by
  simp only [trim,holds_ex,holds_conj,holds_pair,holdsStep,u₂,read_new,read_old]
  <;> rfl

theorem enter (low : r i t ∨ i = t) (h : Next r t i x) : Least r t i x := by
  obtain ⟨j,ji,sub⟩ := h
  exact fun Q b => b i low j ji x (fun y hy => sub y hy Q b)

theorem fixed (trans : G.Closed r t) (big : Bound r t P)
    (cut : B.Valid r (B.ZAx.sep trim.body).form)
    (low : r i t ∨ i = t) : Least r t i x ↔ Next r t i x := by
  refine ⟨?_,enter low⟩
  intro all
  obtain ⟨Q,filter⟩ := separate (p := trim.body) cut (fun _ => t) P
  have row (p : α) : r p Q ↔ r p P ∧ ∃ j y, Pair r p j y ∧ Next r t j y :=
    (filter p).trans (and_congr Iff.rfl (holdsTrim (r := r) (θ := setAt (fun _ => t) 0 p)))
  have read (j y : α) : Entry r Q j y ↔ Entry r P j y ∧ Next r t j y := by
    constructor
    · rintro ⟨p,hp,pair⟩
      obtain ⟨old,k,z,q,n⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := p) (x := j) (y := y)
        (a := k) (b := z) pair q
      exact ⟨⟨p,old,pair⟩,n⟩
    rintro ⟨⟨p,hp,pair⟩,n⟩
    exact ⟨p,(row p).mpr ⟨hp,j,y,pair,n⟩,pair⟩
  have good : Bound r t Q := by
    intro a ha j ja z sub
    have jt : r j t := ha.elim (fun h => trans a h j ja) (fun e => e ▸ ja)
    apply (read a z).mpr
    exact ⟨big a ha j ja z (fun y hy => ((read j y).mp (sub y hy)).1),
      j,ja,fun y hy => enter (.inl jt) ((read j y).mp (sub y hy)).2⟩
  exact ((read i x).mp (all Q good)).2

#print axioms holdsBound
#print axioms fixed
end LTF.TOP2.Branch.InductiveRank
