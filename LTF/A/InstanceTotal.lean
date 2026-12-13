import LTF.A.InternalSubstitution
import LTF.A.UniqueGraph
import LTF.A.ResultScope

/-!
# Uniform existence of the closed arithmetic instance

Both arguments of the graph are variables of the shared PA language.
The domain and range lemmas use arbitrary models, including nonstandard
assignments, prefixes and matrices. Completeness returns PA proofs.
-/
namespace LTF.A
open Laver.Arith (Form PA Term)

namespace Model
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem sat_shape (e : Fin n → M) (b a : Term n) :
    sat e (Outer.shape b a) ↔ ∃ l, Drops (val e a) l (num 0) ∧ Formed (val e b) l := by
  simp only [Outer.shape, sat_ex, sat_and, sat_len_iff, sat_formed, val_lift, val, ext_zero]

theorem Inst.closed_result {a d x y : M} (h : Inst.Cert a (num 2) x d y) :
    Formed (pair d y) (num 0) := by
  have hd := fst_lt_pair d y
  have hy := snd_lt_pair d y
  refine Grammar.formed_iff.mpr ⟨d,hd,y,hy,rfl,?_⟩
  rw [add_zero, zero_add]
  exact Inst.cert_scoped h (lt_trans (add_lt_add_right hy d) (add_lt_add_left hd _))

theorem graph_shape (e : Fin n → M) (b a u : Term n)
    (h : sat e (Outer.instanceGraph b a u)) :
    sat e (Outer.shape b a) ∧ sat e (Outer.shape u (.num 0)) := by
  obtain ⟨l,ha,hb,d,x,y,_,hu,hc⟩ := (sat_instanceGraph ..).mp h
  refine ⟨(sat_shape ..).mpr ⟨l,ha,hb⟩, (sat_shape ..).mpr ⟨num 0,drops_start _,?_⟩⟩
  rw [hu]
  exact Inst.closed_result hc

end Model

namespace Outer

def TotalInstances : Form 0 :=
  .all (.all (.imp (shape (.var 1) (.var 0))
    (.ex (instanceGraph (.var 2) (.var 1) (.var 0)))))

/-- Uniform PA derivation with no standardness conditions on either input. -/
theorem instance_total : PA TotalInstances := by
  apply Model.completeness
  intro M _ _
  rw [TotalInstances, Model.sat]
  intro b
  rw [Model.sat]
  intro a
  rw [Model.sat, Model.sat_shape, Model.sat_ex]
  rintro ⟨l,ha,hb⟩
  obtain ⟨d,x,y,he,hc⟩ := Model.Inst.internal_total ha hb
  exact ⟨Model.pair d y,(Model.sat_instanceGraph ..).mpr ⟨l,ha,hb,d,x,y,he,rfl,hc⟩⟩

/-- Specialize both inputs by simultaneous capture-avoiding substitution
in an arbitrary proof context. -/
theorem instance_of_shape {n : Nat} {Γ : Laver.Arith.Context n} {b a : Term n}
    (h : Laver.Arith.Proof Γ (shape b a)) :
    Laver.Arith.Proof Γ (.ex (instanceGraph b.lift a.lift (.var 0))) := by
  have t : Laver.Arith.Proof (n := 2) [] (.imp (shape (.var 1) (.var 0))
      (.ex (instanceGraph (.var 2) (.var 1) (.var 0)))) := instance_total.fresh.fresh
  have g := proof_sub t (two a b)
  simp only [List.map_nil,Form.sub,Form.ex,shape_sub,instance_sub] at g
  exact .mp g.closed h

def ClosedInstances : Form 0 :=
  .all (.all (.all (.imp (instanceGraph (.var 2) (.var 1) (.var 0))
    (shape (.var 0) (.num 0)))))

theorem instance_closed : PA ClosedInstances := by
  apply Model.completeness
  intro M _ _
  rw [ClosedInstances, Model.sat]
  intro b
  rw [Model.sat]
  intro a
  rw [Model.sat]
  intro u
  rw [Model.sat]
  exact fun h => (Model.graph_shape _ _ _ _ h).2

/-- Exactly the well-formed inputs have an instance. The instance has
zero free slots and is unique among all outputs of this same graph. -/
def UniqueInstances : Form 0 :=
  .all (.all (.iff (shape (.var 1) (.var 0))
    (.ex (.and (instanceGraph (.var 2) (.var 1) (.var 0))
      (.and (shape (.var 0) (.num 0))
        (.all (.imp (instanceGraph (.var 3) (.var 2) (.var 0))
          (.eq (.var 1) (.var 0)))))))))

theorem instance_unique : PA UniqueInstances := by
  apply Model.completeness
  intro M _ _
  have ht := Model.sound (M := M) instance_total Fin.elim0
  have hf := Model.sound (M := M) instance_functional Fin.elim0
  have hc := Model.sound (M := M) instance_closed Fin.elim0
  simp only [TotalInstances, FunctionalInstances, ClosedInstances, UniqueInstances,
    Model.sat, Model.sat_iff, Model.sat_ex, Model.sat_and, Model.sat_instanceGraph,
    Model.sat_shape, Model.val] at ht hf hc ⊢
  intro b a
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ht b a h
    exact ⟨u,hu,hc b a u hu,fun v => hf b a u v hu⟩
  · rintro ⟨u,⟨l,ha,hb,_⟩,_⟩
    exact ⟨l,ha,hb⟩

end Outer
end LTF.A
