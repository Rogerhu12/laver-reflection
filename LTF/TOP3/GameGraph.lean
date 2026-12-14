import LTF.TOP3.GameTotal
import LTF.H6.Bounded

/-!
# Actual internally finite graphs for the game

The values come from an arithmetic function, even at nonstandard
indices. The graph and all its entries use the original bottom
names. PA induction can test for an expected entry in any other
candidate graph without a bound on that candidate.
-/
namespace LTF.TOP3.Signs.Game
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph (Pair Entry AtMost)
variable {M : Type} [Ops M] [IsPA M] {F : M → M} {i j k : M} {f : Base M}

theorem below {x : Base M} (h : rel x (beta k)) :
    ∃ i, lt i k ∧ x = beta i := by
  obtain ⟨i,l,e⟩ := (History.below x.val k).mp h
  exact ⟨i,l,Subtype.ext e⟩

theorem atIndex {x : Base M} (h : AtMost rel x (beta k)) :
    ∃ i, le i k ∧ x = beta i := by
  rcases h with e|e
  · obtain ⟨i,l,t⟩ := below e
    exact ⟨i,le_of_lt l,t⟩
  · exact ⟨_,le_refl _,e⟩

theorem within (h : le i k) : AtMost rel (beta i) (beta k) :=
  h.imp betaMem.mpr (congrArg beta)

theorem inject (h : beta i = beta j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · have t := betaMem.mpr e
    rw [h] at t
    exact (lt_irrefl _ (betaMem.mp t)).elim
  · exact e
  · have t := betaMem.mpr e
    rw [h] at t
    exact (lt_irrefl _ (betaMem.mp t)).elim

structure Chart (F : M → M) (k : M) (f : Base M) : Prop where
  rows : ∀ p, rel p f → ∃ i, le i k ∧ Pair rel p (beta i) (beta (F i))
  hits : ∀ i, le i k → Entry rel f (beta i) (beta (F i))

theorem Chart.small (c : Chart F k f) : Small f := by
  rcases bottom f with s|s
  · exact s
  obtain ⟨_,_,x,y,_,_,pair⟩ := c.rows _ (s (num 0))
  exact (Omega.zero _ x ((pair x).mpr (.inl rfl))).elim

theorem Chart.typed (c : Chart F k f) : Typed f (beta k) := by
  intro p hp
  obtain ⟨i,hi,q⟩ := c.rows _ hp
  exact ⟨_,_,within hi,⟨F i,rfl⟩,q⟩

theorem Chart.read (c : Chart F k f) {v : Base M}
    (h : Entry rel f (beta i) v) : v = beta (F i) := by
  obtain ⟨p,hp,d⟩ := h
  obtain ⟨j,_,t⟩ := c.rows _ hp
  obtain ⟨a,b⟩ := G.op_unique (r := rel) (p := p)
    (x := beta i) (y := v) (a := beta j) (b := beta (F j)) d t
  exact b.trans (congrArg (fun l => beta (F l)) (inject a).symm)

theorem Chart.total (c : Chart F k f) : Total f (beta k) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := atIndex hx
  exact ⟨_,c.hits _ hi,fun _ h => c.read h⟩

private theorem pairDef (t : M → M → Prop) (d : Definable₂ t) :
    Definable₂ (fun i w => ∃ j, t i j ∧ w = Names.ord (num 0) j) := by
  unfold Names.ord pair S
  definable

theorem chartExists (k : M) (d : Definable₂ (fun i j => j = F i)) :
    ∃ f, Chart F k f := by
  let P := fun i w => ∃ j, j = F i ∧ w = Names.ord (num 0) j
  have dp : Definable₂ P := pairDef _ d
  have ok (i : M) (_ : lt i (S k)) : ∃ w, D w ∧ P i w :=
    ⟨_,(beta (F i)).property,F i,rfl,rfl⟩
  obtain ⟨v,dv,hits,rows⟩ := FiniteGraph.graph dp ok
  refine ⟨⟨v,dv⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,w,⟨j,rfl,rfl⟩,op⟩ := rows p.val hp
    exact ⟨i,lt_succ.mp hi,FiniteGraph.pairOf op⟩
  · intro i hi
    obtain ⟨p,hp,w,⟨j,rfl,rfl⟩,op⟩ := hits i (lt_succ.mpr hi)
    exact ⟨⟨p,Names.initial dv hp⟩,hp,FiniteGraph.pairOf op⟩

private theorem expectedAux (R t : M → M → Prop) (f k : M)
    (dr : Definable₂ R) (dt : Definable₂ t) :
    Definable (fun i => le i k → ∃ j, t i j ∧
      G.Reads R f (Names.ord (num 0) i) (Names.ord (num 0) j)) := by
  unfold le G.Reads G.OP G.Double Names.ord pair S
  definable

theorem expected (d : Definable₂ (fun i j => j = F i)) (k : M) (f : Base M) :
    Definable (fun i => le i k → Entry rel f (beta i) (beta (F i))) := by
  have eq : (fun i => le i k → Entry rel f (beta i) (beta (F i))) =
      (fun i => le i k → ∃ j, j = F i ∧
        G.Reads Names.mem f.val (Names.ord (num 0) i) (Names.ord (num 0) j)) := by
    funext i
    apply propext
    apply imp_congr Iff.rfl
    exact ⟨fun e => ⟨_,rfl,FiniteGraph.read.mp e⟩,fun ⟨_,e,t⟩ => by
      rw [e] at t
      exact FiniteGraph.read.mpr t⟩
  rw [eq]
  exact expectedAux _ _ _ _ FiniteGraph.memDef d

#print axioms chartExists
#print axioms expected
end LTF.TOP3.Signs.Game
