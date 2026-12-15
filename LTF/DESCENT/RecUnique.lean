import LTF.DESCENT.RecFormula
import LTF.DESCENT.RecAppend
import LTF.DESCENT.RecTrim
import LTF.DESCENT.RecInduction

/-! Existence and uniqueness are proved together by induction inside
the world. Append one pair for existence. For uniqueness, restrict
any competing witness to the predecessor and use the induction
hypothesis on that restriction. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
  {t x y i j z : X} {b : X → X → Prop} {d : X → X → X → Prop}

/-- No uniqueness outside the natural numbers is required of a rule. -/
def NaturalValue (r : X → X → Prop) (p : X → Prop) : Prop :=
  ∃ z, InOmega r z ∧ p z ∧ ∀ v, InOmega r v → p v → v = z

theorem OneValue.naturalValue {r : X → X → Prop} {p : X → Prop}
    (h : OneValue r p) : NaturalValue r p := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨z,hz,(e z).mpr rfl,fun v _ => (e v).mp⟩

variable (a : Ambient w)
include a

private theorem zeroEq (hi : B.IsNum w.mem 0 i) (hj : B.IsNum w.mem 0 j) : i = j :=
  a.ext i j (fun u => ⟨fun h => (hi u h).elim,fun h => (hj u h).elim⟩)

private theorem atEmpty (hx : InOmega w.mem x) (hz : B.IsNum w.mem 0 i)
    (base : NaturalValue w.mem (b x)) : OneValue w.mem (RecGraph w.mem b d x i) := by
  obtain ⟨u,hu,init,only⟩ := base
  have hi : InOmega w.mem i := (TOP3.Critical.natural i).mpr (fun _ start _ => start _ hz)
  refine ⟨u,hu,fun v => ⟨fun hv => only v (recRange hv) ?_,?_⟩⟩
  · obtain ⟨_,_,f,fn,⟨j,c,hj,hc,bc⟩,_,last⟩ := hv
    rw [a.zeroEq hj hz] at hc
    obtain ⟨_,_,single⟩ := fn.2 i (.inr rfl)
    rw [(single v last).trans (single c hc).symm]
    exact bc
  rintro rfl
  exact a.recStart hx hi hz hu init

private theorem atNext (ind : G.InductiveSet w.mem t) (hi : InOmega w.mem i)
    (prev : OneValue w.mem (RecGraph w.mem b d x i)) (s : B.IsSucc w.mem i j)
    (next : ∀ u, InOmega w.mem u → NaturalValue w.mem (d x u)) :
    OneValue w.mem (RecGraph w.mem b d x j) := by
  obtain ⟨u,hu,old⟩ := prev
  obtain ⟨v,hv,step,only⟩ := next u hu
  have hj : InOmega w.mem j := (TOP3.Critical.natural j).mpr
    (fun c start more => more i ((TOP3.Critical.natural i).mp hi c start more) j s)
  refine ⟨v,hv,fun z => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨y,hy,r⟩ := a.recTrim hi s h
    rw [(old y).mp hy] at r
    exact only z (recRange h) r
  rintro rfl
  exact a.recAppend ((old u).mpr rfl) hj s (a.stepBound ind hi) hv step

theorem recGraph (ind : G.InductiveSet w.mem t) (hx : InOmega w.mem x)
    (hy : InOmega w.mem y) (g : Ternary)
    (law : ∀ θ : Nat → X, Holds w.mem θ (g (j := 4) 1 0 3).body ↔
      RecGraph w.mem b d (θ 1) (θ 0) (θ 3))
    (base : NaturalValue w.mem (b x))
    (next : ∀ u, InOmega w.mem u → NaturalValue w.mem (d x u)) :
    ∃ z, InOmega w.mem z ∧ ∀ v, RecGraph w.mem b d x y v ↔ v = z := by
  have rep := valueRepresented (w := w) (d := RecGraph w.mem b d) g law x
  exact a.natInduction ind rep (fun _ hz => a.atEmpty hx hz base)
    (fun _ hi prev _ s => a.atNext ind hi prev s next) hy

#print axioms recGraph
end LTF.DESCENT.Ambient
