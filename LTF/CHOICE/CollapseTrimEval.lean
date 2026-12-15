import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseNormalize
import LTF.CHOICE.CollapseProject
import LTF.CHOICE.CollapseProduct

/-! Evaluation after trimming depends only on the trace of the
filter on the carrier. -/
namespace LTF.CHOICE.Collapse.Trim
open LTF.G LTF.CHOICE.Collapse.Valuation
variable {X : Type} {r : X → X → Prop} {F G A : X}

theorem trimEval (B : Base r) (cut : ∀ p, r p F ↔ r p A ∧ r p G) (x : X) :
    val B F x = val B G (clean B A x) := by
  let Q := fun a => ∃ b y z, clean B A a = b ∧ val B F a = y ∧ val B G b = z ∧ ¬ y = z
  have dp : Unary r Q := by
    intro Γ instScope u hu
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (cleanDef B A (.wk (.wk (.wk hu))) (.wk (.wk .top)))
      (.both (valDef B F (.wk (.wk (.wk hu))) (.wk .top))
        (.both (valDef B G (.wk (.wk .top)) .top) (.neg (.eq (.wk .top) .top))))
  apply Classical.byContradiction
  intro no
  obtain ⟨a,⟨_,_,_,rfl,rfl,rfl,ne⟩,first⟩ :=
    nameMinimum B.rows B.sep B.foundation dp ⟨x,_,_,_,rfl,rfl,rfl,no⟩
  have ih (u p) (e : Reads r a u p) : val B F u = val B G (clean B A u) :=
    Classical.byContradiction (fun k => first u p e ⟨_,_,_,rfl,rfl,rfl,k⟩)
  apply ne
  apply B.ext
  intro y
  rw [valEntry B F a y,valEntry B G (clean B A a) y]
  constructor
  · rintro ⟨u,p,e,m,rfl⟩
    obtain ⟨l,k⟩ := (cut _).mp m
    exact ⟨_,p,(cleanRead B A a _ p).mpr ⟨l,u,e,rfl⟩,k,(ih u p e).symm⟩
  rintro ⟨v,p,q,k,rfl⟩
  obtain ⟨l,u,e,rfl⟩ := (cleanRead _ _ _ _ _).mp q
  exact ⟨u,p,e,(cut p).mpr ⟨l,k⟩,ih u p e⟩

end LTF.CHOICE.Collapse.Trim

namespace LTF.CHOICE.Collapse
open LTF.G Valuation
variable {X : Type} {r : X → X → Prop} {P Q T : LTF.CHOICE.Poset r}
  {H : P.Cond → Prop} (f : Factors P Q T)
  (C : Q.Context (f.projection.project H)) (B : Base r) (E : P.Context H)

def Literal (f : Factors P Q T) :=
  ∀ q : Q.Cond, ∃ p : P.Cond, p.val = q.val ∧
    ∀ u, P.order.le u p ↔ Q.order.le (f.left u) q

theorem Literal.trace (h : Literal f) {F G : E.Universe}
    (l : FilterSet Q (f.projection.project H) E.mem (E.check B) F)
    (g : FilterSet P H E.mem (E.check B) G) :
    ∀ z, E.mem z F ↔ E.mem z (E.check B Q.base) ∧ E.mem z G := by
  intro z
  constructor
  · intro m
    obtain ⟨q,⟨u,hu,k⟩,rfl⟩ := (l _).mp m
    obtain ⟨p,a,b⟩ := h q
    exact ⟨((E.initial B).edge _ _).mp q.property,
      (g _).mpr ⟨p,E.gen.up ((b u).mpr k) hu,congrArg (E.check B) a⟩⟩
  rintro ⟨mz,m⟩
  obtain ⟨x,mx,rfl⟩ := (E.checkTrace B _ _).mp mz
  let q : Q.Cond := ⟨x,mx⟩
  obtain ⟨p,a,b⟩ := h q
  have hp : H p := (g.old (E.initial B) p).mp (by rw [a]; exact m)
  exact (l _).mpr ⟨q,⟨p,hp,(b p).mp (P.order.refl _)⟩,rfl⟩

theorem Literal.value (h : Literal f) {F : E.Universe}
    (l : FilterSet Q (f.projection.project H) E.mem (E.check B) F) (x : X) :
    extend C (E.initial B) (E.base B) l (C.eval x) = E.eval (Trim.clean B Q.base x) := by
  obtain ⟨G,g⟩ := E.checkedFilter B
  have cut := Literal.trace f B E h l (G := G) g
  rw [liftEval,Trim.trimEval (E.base B) cut,← Trim.cleanUp (E.initial B) B (E.base B)]
  exact selfValue E B g _

#print axioms Literal.value
end LTF.CHOICE.Collapse
