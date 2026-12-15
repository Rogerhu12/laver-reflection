import LTF.CHOICE.Scope
import LTF.CHOICE.TapeLiftTruth
import LTF.CHOICE.TapeLiftCheck
import LTF.CHOICE.RankEmbedding

namespace LTF.CHOICE
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {P : Poset r} {Q : Poset s}
open B.Fm
variable {H : P.Cond → Prop} {K : Q.Cond → Prop}

namespace Poset.Transport
variable (E : Poset.Transport P Q i) (C : P.Context H) (D : Q.Context K)
  (incl : ∀ p : P.Cond, H p → ∃ q : Q.Cond, K q ∧ i p.val = q.val)
include E incl

theorem forward (e : Nat → X) (p : B.Fm)
    (v : Holds C.mem (fun j => C.eval (e j)) p) :
    Holds D.mem (fun j => D.eval (i (e j))) p := by
  obtain ⟨a,g,u⟩ := (forceTruth C p e).truth.mp v
  obtain ⟨b,k,l⟩ := incl a g
  refine (forceTruth D p (fun j => i (e j))).truth.mpr ⟨b,k,?_⟩
  rw [← l]
  exact (E.forceAt p e a.val).mp u

theorem agrees (e : Nat → X) (p : B.Fm) :
    Holds C.mem (fun j => C.eval (e j)) p ↔
      Holds D.mem (fun j => D.eval (i (e j))) p :=
  ⟨E.forward C D incl e p,fun h => Classical.byContradiction
    (fun n => E.forward C D incl e (.neg p) n h)⟩

theorem onNames :
    ∃ g : C.Universe → D.Universe,
      (∀ x, g (C.eval x) = D.eval (i x)) ∧ Elementary C.mem D.mem g := by
  have resp (x y : X) (h : P.Same H x y) : D.eval (i x) = D.eval (i y) :=
    E.forward C D incl (fun j => if j = 0 then x else y) (.eq 0 1) (C.eq_eval.mpr h)
  let g : C.Universe → D.Universe :=
    (Quotient.lift (fun x => D.eval (i x)) resp : Quotient C.setoid → D.Universe)
  refine ⟨g,fun _ => rfl,?_⟩
  intro θ p
  let e := fun j => Classical.choose (C.rep (θ j))
  have eq : θ = fun j => C.eval (e j) :=
    funext fun j => (Classical.choose_spec (C.rep (θ j))).symm
  rw [eq]
  exact E.agrees C D incl e p

end Poset.Transport

theorem Elementary.liftExtension (e : Elementary r s i) (B : Base r) (F : Base s)
    (C : P.Context H) (D : Q.Context K) (base : i P.base = Q.base) (graph : i P.graph = Q.graph)
    (incl : ∀ p : P.Cond, H p → ∃ q : Q.Cond, K q ∧ i p.val = q.val) :
    ∃ g : C.Universe → D.Universe, (∀ x, g (C.eval x) = D.eval (i x)) ∧
      Elementary C.mem D.mem g ∧ ∀ x, g (C.check B x) = D.check F (i x) := by
  have E : Poset.Transport P Q i := ⟨e.asTV P.base,base,graph⟩
  obtain ⟨g,v,t⟩ := E.onNames C D incl
  refine ⟨g,v,t,?_⟩
  intro x
  unfold Poset.Context.check
  rw [v,E.checkNameAt B F]

#print axioms Elementary.liftExtension
end LTF.CHOICE
