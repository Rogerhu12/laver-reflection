import LTF.CHOICE.LiftOverwrite

/-! A criterion for counting all small prefix forcings in a direct
limit extension. The relevant coordinate may depend on the prefix.
No sequence of choices of such coordinates is required. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d k l e j b pool β : X}
  {B : Segment D A levels f t L} {N : Network P}
  {F : B.Frame N s} {i : Sites r D.tail} {S : Base r}

namespace Frame
variable (F : B.Frame N s) (S : Base r) (β : X)

def Covered (b : X) :=
  ∃ (i : Sites r D.tail) (j d k l pool : X), Line F i S d k l pool ∧
    Column S L (F.side i) b i.val j d k l pool ∧ Ordinal r d ∧ r d β

variable {F S β}

theorem Covered.counted (a : F.Covered S β b) (w : Rich r)
    (limits : ∀ c, r c D.direct → Limit r c) : Counted S L b β := by
  obtain ⟨i,j,d,k,l,pool,e,h,ord,low⟩ := a
  obtain ⟨z,v⟩ := S.sep (fun z => z ≠ z) (.neg (.eq .root .root)) D.tail
  have empty (x : X) (m : r x z) : False := ((v x).mp m).2 rfl
  obtain ⟨c,m⟩ := F.atStored limits i
  intro G C
  exact h.count m w (F.writes limits e (fun {_} E => h.regular E) empty) ord low C

theorem countAll (F : B.Frame N s) (S : Base r) (w : Rich r)
    (limits : ∀ c, r c D.direct → Limit r c)
    (cover : ∀ θ, F.Covered S D.tail (F.side θ).base) :
    ∀ θ, Counted S L (F.side θ).base D.tail := by
  intro θ G C
  exact (cover θ).counted w limits C

theorem countedLimit (F : B.Frame N s) (S : Base r) (w : Rich r)
    (limits : ∀ c, r c D.direct → Limit r c) (e : r D.tail D.direct)
    (zero : ∀ (p : P.Cond) z, ¬ r z p.val)
    (cover : ∀ θ, F.Covered S D.tail (F.side θ).base) :
    ∃ q : FullLimit L D.tail, ∀ θ, Counted S L (q.lower θ).base D.tail := by
  obtain ⟨q,k⟩ := F.limitWith (fun b m => (limits b m).1) e zero
  refine ⟨q,?_⟩
  rw [k]
  exact F.countAll S w limits cover

end Frame
#print axioms Frame.countAll
end LTF.CHOICE.Lift.Iteration.Segment
