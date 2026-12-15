import LTF.CHOICE.LiftSeries

/-! Arithmetic traces of ground generics survive projection. The
predicate used for the trace is false on every non-condition, and
therefore does not depend on a default condition. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
open GroundCode

variable {P Q : Poset w.mem} {π : Projection P.order Q.order}
  {G : Q.Cond → Prop} {a : X}

def Trace (w : World M X) {P : Poset w.mem} (H : P.Cond → Prop) (i : M) :=
  ∃ p : P.Cond, H p ∧ p.val = w.read i

theorem traceDef (q : Q.Cond) (g : Definable (fun i => G (clip w Q q i))) :
    Definable (Trace w G) := by
  have eq (i : M) : Trace w G i ↔ w.mem (w.read i) Q.base ∧ G (clip w Q q i) := by
    constructor
    · rintro ⟨p,h,e⟩
      have k : w.mem (w.read i) Q.base := e ▸ p.property
      refine ⟨k,?_⟩
      have z : clip w Q q i = p := by
        unfold clip
        rw [dif_pos k]
        exact Subtype.ext e.symm
      rwa [z]
    rintro ⟨k,h⟩
    exact ⟨_,h,by unfold clip; rw [dif_pos k]⟩
  simp only [Definable,eq]
  exact dp_and (memberDef w Q.base) g

theorem traceProject (e : Stored π a) (i : M) :
    Trace w (π.project G) i ↔ w.mem (w.read i) P.base ∧
      ∃ u v, Trace w G u ∧ Reads w.mem a (w.read u) (w.read v) ∧
        Reads w.mem P.graph (w.read v) (w.read i) := by
  constructor
  · rintro ⟨p,⟨q,h,l⟩,k⟩
    refine ⟨k ▸ p.property,w.quote q.val,w.quote (π.down q).val,
      ⟨q,h,(w.read_quote _).symm⟩,?_,?_⟩
    · rw [w.read_quote,w.read_quote]
      exact (e q _).mpr rfl
    rw [w.read_quote,← k]
    exact l
  rintro ⟨m,u,v,⟨q,h,k⟩,b,c⟩
  rw [← k] at b
  rw [← (e q _).mp b] at c
  exact ⟨⟨w.read i,m⟩,⟨q,h,c⟩,rfl⟩

theorem traceProjectDef (e : Stored π a) (g : Definable (Trace w G)) :
    Definable (Trace w (π.project G)) := by
  simp only [Definable,traceProject (G := G) e]
  apply dp_and
  · exact memberDef w _
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₁ g <;> definable
  apply dp_and <;> apply app₂ (readsDef w _) <;> definable

#print axioms traceProjectDef
end LTF.CHOICE.Lift
