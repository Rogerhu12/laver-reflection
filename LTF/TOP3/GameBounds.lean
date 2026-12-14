import LTF.TOP3.GameGraph

/-!
# A single reserve for a bounded family of graphs

A bound on the values of a recursion gives a bound on every graph
using them. Three applications of the bounded family construction
cover the two inner sets, their ordered pair and the graph.
-/
namespace LTF.TOP3.Signs.Game
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph (Doubleton)
variable {M : Type} [Ops M] [IsPA M] {k n a b : M}

def HoldsRows (a b : M) :=
  ∀ f : Base M, (∀ z, rel z f → lt z.val a) → lt f.val b

omit [IsPA M] in
private theorem capDef (a : M) (D R : M → M → Prop)
    (d : Definable₂ D) (m : Definable₂ R) :
    Definable (fun x => D x (num 0) ∧ ∀ z, R z x → lt z a) := by
  definable

theorem rowCap (a : M) : ∃ b, HoldsRows a b := by
  have dq := capDef a Names.domain Names.mem FiniteGraph.domainDef FiniteGraph.memDef
  obtain ⟨f,hf,finite,read⟩ := FiniteGraph.boundedFamily (n := a) (h := num 0) dq
    (fun _ h => h.1) (fun _ h => h.2)
  refine ⟨f,?_⟩
  intro x hx
  apply FiniteGraph.lessOfFinite hf finite
  exact (read x.val).mpr ⟨x.property,fun z hz => hx ⟨z,Names.initial x.property hz⟩ hz⟩

theorem HoldsRows.two (h : HoldsRows a b) {x y z : Base M}
    (pair : Doubleton rel z x y) (hx : lt x.val a) (hy : lt y.val a) : lt z.val b := by
  apply h
  intro u hu
  rcases (pair u).mp hu with rfl|rfl
  · exact hx
  · exact hy

def Reserve (n b : M) :=
  le (num 5) b ∧ ∀ (F : M → M) (k : M) (f : Base M),
    le k n → (∀ i, le i k → le (F i) n) → Chart F k f → le f.val b

theorem Reserve.mono (h : Reserve n a) (lt : le a b) : Reserve n b :=
  ⟨le_trans h.1 lt,fun F k f l m c => le_trans (h.2 F k f l m c) lt⟩

theorem reserve (n : M) : ∃ b, Reserve n b := by
  let a := (beta (S n)).val
  obtain ⟨u,one⟩ := rowCap a
  obtain ⟨v,two⟩ := rowCap u
  obtain ⟨w,three⟩ := rowCap v
  refine ⟨add w (num 5),le_add_left _ _,?_⟩
  intro F k f hk small c
  apply le_trans _ (le_add_right _ _)
  apply le_of_lt
  apply three
  intro p hp
  obtain ⟨i,hi,x,y,xx,xy,outer⟩ := c.rows p hp
  have ia : lt (beta i).val a := betaInc (lt_succ.mpr (le_trans hi hk))
  have fa : lt (beta (F i)).val a := betaInc (lt_succ.mpr (small i hi))
  exact two.two outer (one.two xx ia ia) (one.two xy ia fa)

#print axioms reserve
end LTF.TOP3.Signs.Game
