import LTF.H6.ReadBound
import LTF.H6.Graph

/-!
# A width-one requirement on the representation of truth

At a single fixed formula code for the equality of slot zero with
itself, every one-name assignment contributes a true instance. The
assignments have no common PA bound. This isolates a requirement on
the truth set independently of the eventual choice of the embedding.
-/
namespace LTF.H6.Atomic
open LTF.B.ArithGraph (Pair Entry)
open LTF.B.Fm (Holds)
open LTF.H6.Names (mem boundary)
open LTF.A.Model

section Syntax
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (tarski mapsTo)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α} {m : Nat}

theorem pairOnly (n V F T : Fin m) (ht : Holds r θ (tarski n V F T).body) :
    ∀ w, r w (θ T) → ∃ p s, Pair r w p s := by
  rw [tarski,holds_conj] at ht
  intro w hw
  have g := ht.1 w
  rw [holds_arr,holds_mem,read_old,read_new] at g
  have entry := g hw
  change Holds r (B.Fm.setAt θ m w) (existsF (existsF
    (conj (B.ArithGraph.mem (u (fresh (m+1))) (u₃ F))
      (conj (mapsTo (fresh (m+2)) (u₃ n) (u₃ V))
        (orderedPair (u₂ (fresh m)) (u (fresh (m+1))) (fresh (m+2))))))).body at entry
  simp only [holds_ex,holds_conj,holds_pair,u₂,read_old,read_new] at entry
  obtain ⟨p,s,_,_,q⟩ := entry
  exact ⟨p,s,q⟩

end Syntax

variable {M : Type} [Ops M] [IsPA M] {h j : M} {V T p : Obj h}

def Unbounded (T p : Obj h) :=
  ∀ b, ∃ s, Entry rel T p s ∧ lt b s.val

/-- The same p works for every requested lower bound. -/
theorem allAssignments (test : Table rel (Omega.numeral h (num 1)) V T)
    (contains : ∀ b, rel (Omega.numeral h b) V)
    (code : Node rel 0 p (Omega.numeral h (num 0)) (Omega.numeral h (num 0))) :
    Unbounded T p := by
  intro b
  let x := Omega.numeral h b
  let i := Omega.numeral h (num 0)
  obtain ⟨w,pair⟩ := makePair i x
  obtain ⟨s,one⟩ := makeTwo w w
  obtain ⟨map,read,_⟩ := assignment (singleDomain h) pair pair one
    (fun _ => rfl) (contains b) (contains b)
  have hi : rel i (Omega.numeral h (num 1)) := (singleDomain h i).mpr (.inl rfl)
  have yes : Entry rel T p s :=
    (evaluate (test s map).1 (single map.1) hi hi code read read).mpr rfl
  have bx : lt b x.val := snd_lt_pair _ _
  have xs := (FiniteGraph.read_lt (FiniteGraph.finite_double one) read).2
  exact ⟨s,yes,lt_trans bx xs⟩

theorem required (test : Table rel (Omega.numeral h (num 1)) V T)
    (contains : ∀ b, rel (Omega.numeral h b) V) :
    ∃ p, Unbounded T p := by
  let i := Omega.numeral h (num 0)
  obtain ⟨p,code⟩ := makeNode i i (k := 0) (t := i) (Omega.zero h)
  exact ⟨p,allAssignments test contains code⟩

theorem notFinite (unb : Unbounded T p) : ¬ FiniteGraph.FiniteName T.val := by
  intro fin
  obtain ⟨s,hs,large⟩ := unb T.val
  exact lt_asymm large (FiniteGraph.read_lt fin hs).2

theorem notFunction (unb : Unbounded T p) : ¬ Single rel T := by
  intro unique
  obtain ⟨s,hs,_⟩ := unb (num 0)
  obtain ⟨t,ht,large⟩ := unb s.val
  rw [unique _ _ _ hs ht] at large
  exact lt_irrefl _ large

theorem noZero (typed : ∀ w, rel w T → ∃ a b, Pair rel w a b) :
    ¬ rel (Omega.numeral h (num 0)) T := by
  intro hz
  obtain ⟨_,_,u,_,_,_,d⟩ := typed _ hz
  exact Omega.zero h u ((d _).mpr (.inl rfl))

theorem nonrepresentable (typed : ∀ w, rel w T → ∃ a b, Pair rel w a b)
    (unb : Unbounded T p) : False := by
  have nz := noZero typed
  change mem (Names.ord (num 0) (num 0)) T.val → False at nz
  rcases Names.inspect T.property with ⟨i,k,e,_⟩|⟨i,e,_⟩|⟨s,e,_,_⟩|⟨i,e,_⟩
  · obtain ⟨_,⟨w,hw,_⟩,_⟩ := unb (num 0)
    change mem w.val T.val at hw
    rw [e] at hw nz
    exact nz (Names.ordinalHasZero hw)
  · rw [e] at nz
    exact nz (Names.mem_bound.mpr (Names.finite_dom _ _))
  · exact notFinite unb (.inr ⟨s,e⟩)
  · apply notFunction unb
    intro x y z a b
    have l := FiniteGraph.read.mp a
    have r := FiniteGraph.read.mp b
    rw [e] at l r
    exact Subtype.ext (Names.target_unique (Names.graph_eq.mp l).2 (Names.graph_eq.mp r).2)

theorem noTarski {m : Nat} {θ : Nat → Obj h} (n X F A : Fin m)
    (en : θ n = Omega.numeral h (num 1)) (ev : (θ X).val = boundary j) :
    ¬ Holds rel θ (B.EmbeddingFormula.tarski n X F A).body := by
  intro ht
  have test := from_tarski n X F A ht
  rw [en] at test
  have contains (b : M) : rel (Omega.numeral h b) (θ X) := by
    change mem _ (θ X).val
    rw [ev,Names.mem_bound]
    exact Names.finite_dom _ _
  obtain ⟨_,unb⟩ := required test contains
  exact nonrepresentable (pairOnly n X F A ht) unb

#print axioms allAssignments
#print axioms required
#print axioms noTarski
end LTF.H6.Atomic
