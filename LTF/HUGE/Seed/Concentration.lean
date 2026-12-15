import LTF.HUGE.Seed.OrderType

/-! The order type comparison is one bounded predicate on the full internal index set. Each successor witness lies in the same rank level. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def Hit (r : X → X → Prop) (K x i : X) :=
  ∃ j a b, Next r i j ∧ Reads r K i a ∧ Reads r K j b ∧ TraceType r x b a

def AllTraces (r : X → X → Prop) (K n x : X) :=
  ∀ i, r i n → Hit r K x i

def Tested (r : X → X → Prop) (V K x i : X) :=
  ∃ j, r j V ∧ Next r i j ∧ ∃ a, Reads r K i a ∧ ∃ b, Reads r K j b ∧ TraceType r x b a

theorem hit_iff (D : Boundary r V) {K : X} (u : r a V) :
    Tested r V K x a ↔ Hit r K x a :=
  ⟨fun ⟨j,_,n,p,h,q,g,t⟩ => ⟨j,p,q,n,h,g,t⟩,
    fun ⟨j,p,q,n,h,g,t⟩ => ⟨j,D.next u n,n,p,h,q,g,t⟩⟩

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

theorem hit (K : Name A h k) (a : Name A l m) (i : Name A p q) :
    Parallel A (fun t => Hit r (h t) (l t) (p t)) (fun t => Hit r (k t) (m t) (q t)) := by
  have d : Parallel A (fun t => Tested r V (h t) (l t) (p t))
      (fun t => Tested r W (k t) (m t) (q t)) := by
    unfold Tested
    apply ex
    apply both
    · exact .next i.wk .top
    apply value K.wk i.wk
    apply value K.wk.wk Name.top.wk
    exact .traceType a.wk.wk.wk .top Name.top.wk
  exact d.adjust (fun _ v => hit_iff E.src (i.low v)) (fun _ v => hit_iff E.tgt (i.high v))

theorem allTraces (K : Name A h k) (b : Name A l m) (u : Name A p q) :
    Parallel A (fun t => AllTraces r (h t) (l t) (p t))
      (fun t => AllTraces r (k t) (m t) (q t)) := by
  unfold AllTraces
  apply onSet b
  exact .hit K.wk u.wk .top

#print axioms allTraces
end Parallel

end LTF.HUGE.Standard.Seed
