import LTF.CHOICE.LiftTrace

/-! Padding into the final order and producing all three quotient
contexts for the lift. The inclusion is obtained in a projection of
the chosen total generic. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

namespace Series
variable (U : Series w) {ground : Base w.mem}
  {L : Poset w.mem} {a : X}

theorem start (p : (U.pos (S (num 0))).Cond)
    (fixed : ∀ t, (U.pos (S (num 0))).order.le t
      (U.image (num 0) ((U.link (num 0)).down t)))
    (mono : ∀ {x y}, (U.pos (num 0)).order.le x y →
      (U.pos (S (num 0))).order.le (U.image (num 0) x) (U.image (num 0) y)) :
    U.Master (num 0) :=
  ⟨p,alignedOfFixed _ _ fixed mono p⟩

theorem padded (c : U.Coding) (m : M) (zero : U.Master (num 0))
    (steps : ∀ i, le i m → Nonempty (U.Step ground i))
    {π : Projection (U.pos (S (S m))).order L.order}
    (e : Stored π a) (pad : ∀ p, ∃ q, π.down q = p) :
    ∃ q : L.Cond, Aligned (U.link (S m)) (U.image (S m)) (π.down q) ∧
      ∀ G, L.Ground G → G q →
        (U.pos (S (S m))).Ground (π.project G) ∧
        (U.pos (S m)).Ground ((U.link (S m)).project (π.project G)) ∧
        ∀ x, (U.link (S m)).project (π.project G) x → π.project G (U.image (S m) x) := by
  obtain ⟨p,h⟩ := U.reach c (S m) zero (fun i l => steps i (lt_succ.mp l))
  obtain ⟨q,k⟩ := pad p
  subst p
  refine ⟨q,h,?_⟩
  intro G g m'
  have b := groundProject g ground.sep e
  exact ⟨b,groundLift b ground.sep (U.down (S m)) h ⟨q,m',(U.pos (S (S m))).order.refl _⟩⟩

theorem contexts (c : U.Coding) (m : M) (zero : U.Master (num 0))
    (steps : ∀ i, le i m → Nonempty (U.Step ground i))
    {π : Projection (U.pos (S (S m))).order L.order}
    (e : Stored π a) (pad : ∀ p, ∃ q, π.down q = p) :
    ∃ G, L.Context G ∧ Definable (Trace w G) ∧
      (U.pos (S (S m))).Context (π.project G) ∧ Definable (Trace w (π.project G)) ∧
      (U.pos (S m)).Context ((U.link (S m)).project (π.project G)) ∧
      Definable (Trace w ((U.link (S m)).project (π.project G))) ∧
      ∀ x, (U.link (S m)).project (π.project G) x → π.project G (U.image (S m) x) := by
  obtain ⟨q,_,h⟩ := U.padded c m zero steps e pad
  obtain ⟨G,g,k,d⟩ := GroundCode.through w L q
  obtain ⟨b,l,f⟩ := h G g k
  have v := traceDef (G := G) q d
  have u := traceProjectDef e v
  exact ⟨G,⟨ground.rows,ground.sep,g⟩,v,⟨ground.rows,ground.sep,b⟩,u,
    ⟨ground.rows,ground.sep,l⟩,traceProjectDef (U.down (S m)) u,f⟩

end Series
#print axioms Series.contexts
end LTF.CHOICE.Lift
