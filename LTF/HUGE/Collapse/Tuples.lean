import LTF.HUGE.Collapse.Skolem
import LTF.HUGE.Set.Coding

/-! Closure under the two operations required to form an assignment.
The induction that adjoins a final ordered pair is over the model's
omega, using a first-order predicate on the whole assignment graph. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {L M w n s : X}

def Adjoin (r : X → X → Prop) (a b c : X) := ∀ z, r z c ↔ r z a ∨ z = b

theorem adjDef : D3 r (Adjoin r) := by
  intro Γ sc a b c i j v
  unfold Adjoin
  apply TypedPure.all
  exact .iff' (.mem .top (.wk v)) (.either (.mem .top (.wk i)) (.eq .top (.wk j)))

theorem Kit.readMem (Z : Kit r) (p : OP r i y a) (m : Reads r f i y) : r a f := by
  obtain ⟨b,h,q⟩ := m
  exact Z.opEq q p ▸ h

theorem Kit.lastPair (Z : Kit r) (p : Next r n s) (m : MapsTo r f s M) :
    ∃ g y b, MapsTo r g n M ∧ r y M ∧ OP r n y b ∧ Adjoin r g b f := by
  have d : D2 r (Reads r f) := fun i y => .reads (par f) i y
  obtain ⟨g,u,v⟩ := Z.build n M d (fun _ _ _ e => value m e)
    (fun i l => m.2.1 i ((p i).mpr (.inl l)))
  obtain ⟨y,e,h⟩ := read m (stepMem p)
  obtain ⟨b,o⟩ := Z.op n y
  refine ⟨g,y,b,u,h,o,fun z => ⟨?_,?_⟩⟩
  · intro j
    obtain ⟨i,w,l,q⟩ := m.1 z j
    rcases (p i).mp l with a|a
    · exact .inl (Z.readMem q ((v i w).mpr ⟨a,z,j,q⟩))
    subst i
    have eq := unique m (x := n) (y := w) ⟨z,j,q⟩ e
    subst w
    exact .inr (Z.opEq q o)
  · rintro (j|j)
    · obtain ⟨i,w,_,q⟩ := u.1 z j
      exact Z.readMem q ((v i w).mp ⟨z,j,q⟩).2
    exact j.symm ▸ Z.readMem o e

structure FiniteClosure (r : X → X → Prop) (M w : X) : Prop where
  nums : Sub r w M
  pair : ∀ i, r i M → ∀ j, r j M → ∀ b, OP r i j b → r b M
  adj : ∀ i, r i M → ∀ j, r j M → ∀ b, Adjoin r i j b → r b M

theorem FiniteClosure.tuples (c : FiniteClosure r M w) (Z : Kit r) (ind : InductiveSet r w)
    (nat : ∀ i, r i w ↔ Arithmetic.Natural r i) (l : r n w) :
    ∀ f, MapsTo r f n M → r f M := by
  let P := fun n => ∀ f, MapsTo r f n M → r f M
  have p : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    exact .imp (pMap .top (.wk .root) (par M)) (.mem .top (par M))
  refine Arithmetic.natInduct Z.B ind p ?_ ?_ ((nat n).mp l)
  · intro o h f m
    have e : EmptyAt r f := by
      intro b u
      obtain ⟨i,_,v,_⟩ := m.1 b u
      exact h i v
    exact c.nums f ((nat f).mpr (Arithmetic.zero Z.B e))
  intro i g prev j step f m
  obtain ⟨a,y,b,q,hy,o,v⟩ := Z.lastPair step m
  have bm := c.pair i (c.nums i ((nat i).mpr g)) y hy b o
  exact c.adj a (prev a q) b bm f v

theorem finiteClosures (S : Seed r I U k t) (C : Catalogue r t L) :
    Large r U (fun x => (∀ i, Hull r L x i → ∀ j, Hull r L x j →
      ∀ p, OP r i j p → Hull r L x p) ∧
      (∀ i, Hull r L x i → ∀ j, Hull r L x j → ∀ p, Adjoin r i j p → Hull r L x p)) := by
  have q : D3 r (OP r) := fun u v w => .op u v w
  have R := TOP2.rankBound C.lim (stageOf (C.Z.B.stageAt C.lim.1))
  apply ((skolem₂ S C q).both (skolem₂ S C adjDef) S.F).cut S.F
  rintro x m ⟨a,b⟩
  have sub : ∀ {z}, Hull r L x z → r z (C.Z.B.stage t) := fun {_} => C.sub (S.sub m)
  constructor
  · intro i hi j hj p e
    obtain ⟨v,u,w⟩ := a i hi j hj ⟨p,R.pair (sub hi) (sub hj) e,e⟩
    exact S.Z.opEq w e ▸ u
  intro i hi j hj p e
  obtain ⟨A,_,cl,ia,ja,put⟩ := R.common i j (sub hi) (sub hj)
  have pv : r p (C.Z.B.stage t) := by
    apply put
    intro z l
    rcases (e z).mp l with g|g
    · exact cl i ia z g
    exact g.symm ▸ ja
  obtain ⟨v,u,w⟩ := b i hi j hj ⟨p,pv,e⟩
  have eq : v = p := S.Z.ext (fun z => (w z).trans (e z).symm)
  exact eq ▸ u

#print axioms FiniteClosure.tuples
#print axioms finiteClosures
end LTF.HUGE.Standard.Collapse
