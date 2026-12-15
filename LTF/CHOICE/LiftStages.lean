import LTF.CHOICE.LiftTrans

/-! The forcing exists for any fixed schedule of coordinate parameters
and name levels. All stages are read from one ground set, with a pure
graph permitting comparison between different lengths. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}

def Stage (D : Policy P) (i v : X) := Recursion.Computes r D.Compute i v

theorem stageFormula (S : Sets r) (D : Policy P) : Formula r (Stage D) :=
  Recursion.computesPure (D.rule S)

theorem stageUnique (S : Base r) (h : Stage D i x) (k : Stage D i y) : x = y :=
  Recursion.unique S (D.rule S.toSets) h k

theorem stages (S : Base r) (w : Rich r) (P : Poset r)
    (A : Parameters X) (levels tail direct t : X) (ord : Ordinal r t)
    (old : ∀ (p : P.Cond) j, r j tail → Stock.Trim r j p.val p.val)
    (apart : ∀ p : P.Cond, Apart r p.val tail) :
    ∃ (D : Policy P) (f : X) (L : Poset r), Prescribed D A levels tail direct ∧
      Run D f t ∧ D.Result t f L.base L.graph ∧
      (∀ z, OP r L.base L.graph z → Stage D t z) ∧
      ∀ i, r i t → ∃ Q : Poset r, Reports r f i Q ∧ D.Result i f Q.base Q.graph := by
  obtain ⟨D,f,a,b,d,h,k⟩ := prepare S w P A levels tail direct t
  have G : Geometry D := ⟨by rw [d.stages]; exact old,by rw [d.stages]; exact apart⟩
  obtain ⟨v,l⟩ := valid S h G d ord
  refine ⟨D,f,(v a b k).poset,d,h,k,fun _ o => h.final S k o,?_⟩
  exact fun i m => (l i m).read S.toSets h m

theorem initialStage (S : Base r) (h : Run D f t) (k : r i t) (z : X) :
    Reads r f i z ↔ Stage D i z := by
  constructor
  · exact fun m => ⟨f,h.1,m⟩
  intro e
  obtain ⟨y,w⟩ := h.2 i k
  rwa [stageUnique S e (show Stage D i y from ⟨f,h.1,w⟩)]

#print axioms stages
#print axioms initialStage
end LTF.CHOICE.Lift.Iteration
