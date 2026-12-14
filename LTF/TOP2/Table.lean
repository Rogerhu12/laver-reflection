import LTF.H6.Atomic
import LTF.G.Rows

/-!
# The complete satisfaction test at one internal width

All variables below, including the width, the formula and the assignment,
are objects of the same structure. The five equations concern entries
of one set of ordered pairs. The first conjunct also excludes stray
members of that set. No well-foundedness of the external membership
relation is used to decode the formula.
-/
namespace LTF.TOP2
open LTF.B.Fm (Holds)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula
open LTF.H6.FiniteGraph (Maps holds_maps)
open LTF.H6.Atomic (Node Tagged Rule holds_tag holds_node)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

def AgreesOff (r : α → α → Prop) (i s t : α) :=
  ∀ j y, j ≠ i ∧ Entry r s j y → Entry r t j y

def AllValue (r : α → α → Prop) (n V S s i a : α) :=
  ∀ t, Maps r t n V ∧ AgreesOff r i s t → Entry r S a t

def TableDomain (r : α → α → Prop) (n V F S : α) :=
  ∀ w, r w S → ∃ p s, r p F ∧ Maps r s n V ∧ Pair r w p s

def RulesAt (r : α → α → Prop) (n V F S s : α) :=
  Rule r 0 Eq n S s ∧ Rule r 1 r n S s ∧
  (∀ a p, r a F ∧ Tagged r 2 p a →
    (Entry r S p s ↔ ¬ Entry r S a s)) ∧
  (∀ a b p, r a F ∧ r b F ∧ Node r 3 p a b →
    (Entry r S p s ↔ (Entry r S a s → Entry r S b s))) ∧
  (∀ i a p, r i n ∧ r a F ∧ Node r 4 p i a →
    (Entry r S p s ↔ AllValue r n V S s i a))

def FullTable (r : α → α → Prop) (n V F S : α) :=
  TableDomain r n V F S ∧ ∀ s, Maps r s n V → RulesAt r n V F S s

private theorem holds_not (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

theorem holds_agreesOff (i s t : Fin m) :
    Holds r θ (agreesOff i s t).body ↔ AgreesOff r (θ i) (θ s) (θ t) := by
  let j := u (fresh m)
  let y := fresh (m+1)
  change Holds r θ (univ (univ (arr
    (conj (neg (eq j (u₂ i))) (entry (u₂ s) j y)) (entry (u₂ t) j y)))).body ↔ _
  simp only [holds_univ,holds_arr,holds_conj,holds_not,holds_eq,holds_entry,
    j,y,u₂,read_new,read_old,AgreesOff,Ne]

theorem holds_allValue (n V S s i a : Fin m) :
    Holds r θ (allValue n V S s i a).body ↔
      AllValue r (θ n) (θ V) (θ S) (θ s) (θ i) (θ a) := by
  change Holds r θ (univ (arr
    (conj (mapsTo (fresh m) (u n) (u V)) (agreesOff (u i) (u s) (fresh m)))
    (entry (u S) (u a) (fresh m)))).body ↔ _
  simp only [holds_univ,holds_arr,holds_conj,holds_maps,holds_agreesOff,
    holds_entry,read_new,read_old,AllValue]

theorem holds_atomRule (k : Nat) (R : Binary) (P : α → α → Prop)
    (hr : ∀ {d} (σ : Nat → α) (x y : Fin d), Holds r σ (R x y).body ↔ P (σ x) (σ y))
    (n S s : Fin m) :
    Holds r θ (atomRule k R n S s).body ↔ Rule r k P (θ n) (θ S) (θ s) := by
  let i := u₂ (fresh m)
  let j := u (fresh (m+1))
  let p := fresh (m+2)
  change Holds r θ (univ (univ (univ (arr
    (conj (mem i (u₃ n)) (conj (mem j (u₃ n)) (binary k p i j)))
    (equivF (entry (u₃ S) p (u₃ s)) (atomValue R (u₃ s) i j)))))).body ↔ _
  simp only [holds_univ,holds_arr,holds_conj,holds_mem,holds_node,holds_equiv,
    holds_entry,H6.Atomic.holds_value R P hr,i,j,p,u₃,u₂,read_old,read_new,Rule]

/- Name the three compound clauses so that the binder shifts in each
one can be checked independently of the rest of the conjunction. -/
private def negPart (F S s : Fin m) : Scoped m :=
  let a := u (fresh m)
  let p := fresh (m+1)
  univ (univ (arr (conj (mem a (u₂ F)) (tag 2 p a))
    (equivF (entry (u₂ S) p (u₂ s)) (neg (entry (u₂ S) a (u₂ s))))))

private def impPart (F S s : Fin m) : Scoped m :=
  let a := u₂ (fresh m)
  let b := u (fresh (m+1))
  let p := fresh (m+2)
  univ (univ (univ (arr (conj (mem a (u₃ F)) (conj (mem b (u₃ F)) (binary 3 p a b)))
    (equivF (entry (u₃ S) p (u₃ s))
      (arr (entry (u₃ S) a (u₃ s)) (entry (u₃ S) b (u₃ s)))))))

private def allPart (n V F S s : Fin m) : Scoped m :=
  let i := u₂ (fresh m)
  let a := u (fresh (m+1))
  let p := fresh (m+2)
  univ (univ (univ (arr (conj (mem i (u₃ n)) (conj (mem a (u₃ F)) (binary 4 p i a)))
    (equivF (entry (u₃ S) p (u₃ s)) (allValue (u₃ n) (u₃ V) (u₃ S) (u₃ s) i a)))))

private def rowPart (n V F S s : Fin m) : Scoped m :=
  conj (atomRule 0 eq n S s) (conj (atomRule 1 mem n S s)
    (conj (negPart F S s) (conj (impPart F S s) (allPart n V F S s))))

private theorem holds_rowPart (n V F S s : Fin m) :
    Holds r θ (rowPart n V F S s).body ↔ RulesAt r (θ n) (θ V) (θ F) (θ S) (θ s) := by
  simp only [rowPart,holds_conj,holds_atomRule 0 eq Eq (r := r) (fun _ => holds_eq),
    holds_atomRule 1 mem r (fun _ => holds_mem),negPart,impPart,allPart,
    holds_univ,holds_arr,holds_mem,holds_tag,holds_node,holds_equiv,holds_entry,
    holds_not,holds_allValue,u₃,u₂,read_old,read_new,RulesAt]

theorem holds_tarski (n V F S : Fin m) :
    Holds r θ (tarski n V F S).body ↔ FullTable r (θ n) (θ V) (θ F) (θ S) := by
  let w := u₂ (fresh m)
  let p := u (fresh (m+1))
  let s := fresh (m+2)
  change Holds r θ (conj
    (univ (arr (mem (fresh m) (u S)) (existsF (existsF
      (conj (mem p (u₃ F)) (conj (mapsTo s (u₃ n) (u₃ V)) (orderedPair w p s)))))))
    (univ (arr (mapsTo (fresh m) (u n) (u V))
      (rowPart (u n) (u V) (u F) (u S) (fresh m))))).body ↔ _
  simp only [holds_conj,holds_univ,holds_arr,holds_mem,holds_ex,holds_maps,
    holds_pair,holds_rowPart,w,p,s,u₃,u₂,read_old,read_new,FullTable,TableDomain]

theorem FullTable.typed {n V F S p s : α} (h : FullTable r n V F S)
    (e : Entry r S p s) : r p F ∧ Maps r s n V := by
  obtain ⟨w,hw,pair⟩ := e
  obtain ⟨q,t,hq,ht,other⟩ := h.1 w hw
  obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := w) (x := p) (y := s)
    (a := q) (b := t) pair other
  exact ⟨hq,ht⟩

#print axioms holds_tarski
#print axioms FullTable.typed
end LTF.TOP2
