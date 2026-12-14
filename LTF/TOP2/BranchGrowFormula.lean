import LTF.TOP2.BranchGrowTick

/-!
# Two successor matrices and the natural induction cut

The input and output of the collection matrix occupy slots 0
and 1. Slot 2 is the starting ordinal. The two separations use
the original zero slot and one parameter.
-/
namespace LTF.TOP2.Branch.Grow
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (ordinal)
open LTF.B.Fm (Holds setAt)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

def tick (a n y : Fin m) : Scoped m :=
  let H := fresh m
  let i := u (fresh (m+1))
  let b := fresh (m+2)
  let j := u (fresh (m+3))
  let c := fresh (m+4)
  existsF (conj (entry H (u n) (u y))
    (univ (univ (arr (entry (u₂ H) i b)
      (disj (conj (numeral 0 i) (eq b (u₂ (u a))))
        (existsF (existsF (conj (successor j (u₂ i))
          (conj (successor c (u₂ b)) (entry (u₂ (u₂ H)) j c))))))))))

theorem holdsTick (a n y : Fin m) :
    Holds r θ (tick a n y).body ↔ Tick r (θ a) (θ n) (θ y) := by
  simp only [tick,holds_ex,holds_conj,holds_entry,holds_univ,holds_arr,holds_disj,
    holds_numeral,B.IsNum,holds_eq,holds_successor,u₂,read_old,read_new,Tick]
  <;> rfl

def regular (x : Fin m) : Scoped m :=
  let s := fresh m
  let v := fresh (m+1)
  let z := fresh (m+2)
  conj (ordinal x) (neg (existsF (conj (mem (u x) s)
    (univ (arr (mem v (u s)) (existsF (conj (mem z (u₂ s)) (mem z (u v)))))))))

theorem holdsRegular (x : Fin m) :
    Holds r θ (regular x).body ↔ Regular r (θ x) := by
  have hn {k : Nat} (p : Scoped k) (η : Nat → α) :
      Holds r η (neg p).body ↔ ¬ Holds r η p.body := Iff.rfl
  simp only [regular,holds_conj,holds_ordinal,hn,holds_ex,holds_mem,holds_univ,holds_arr,
    u₂,read_old,read_new,Regular,G.W,G.Falling]
  <;> rfl

def run := (tick (m := 3) 2 0 1).body

def succeed : Scoped 2 :=
  existsF (conj (tick 1 0 2) (conj (regular 2) (univ (arr (tick 1 0 3) (eq 3 2)))))

theorem atSucceed : Holds r θ succeed.body ↔ Successful r (θ 1) (θ 0) := by
  simp only [succeed,holds_ex,holds_conj,holdsTick,holdsRegular,holds_univ,holds_arr,
    holds_eq,Successful]
  <;> rfl

def reached : Scoped 2 := existsF (conj (natural 2) (tick 1 2 0))

theorem atReached :
    Holds r θ reached.body ↔ ∃ n, InOmega r n ∧ Tick r (θ 1) n (θ 0) := by
  simp only [reached,holds_ex,holds_conj,holds_natural,holdsTick]
  <;> rfl

#print axioms holdsTick
#print axioms holdsRegular
#print axioms atSucceed
#print axioms atReached
end LTF.TOP2.Branch.Grow
