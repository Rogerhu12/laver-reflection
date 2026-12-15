import LTF.TOPQUOT.RawWorld

/-! Apply the name of the shift to a whole PA assignment, leaving its
implicit tail implicit. The induction ranges over assignment codes. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

def imageName (a : M) := pair (num 1) a

def ImageEnv (e f : M) :=
  ∀ i x, Lookup e i x → Lookup f i (imageName x) ∨ (x = num 1 ∧ Lookup f i (num 1))

theorem imageEnvDef : Definable₂ (ImageEnv (M := M)) := by
  unfold Definable₂ ImageEnv imageName
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply Assignment.dpLookup <;> apply dt_var
  apply dp_or
  · apply Assignment.dpLookup
    · apply dt_var
    · apply dt_var
    exact dt_pair (dt_const _) (dt_var _)
  apply dp_and
  · exact dp_eq (dt_var _) (dt_const _)
  exact Assignment.dpLookup (dt_var _) (dt_var _) (dt_const _)

theorem imageEnv (e : M) : ∃ f, ImageEnv e f := by
  let P := fun a : M => ∃ b, ImageEnv a b
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply app₂ imageEnvDef <;> apply dt_var
  change P e
  apply strong_induction_on e dp
  intro u ih
  rcases H.zero_or_pair u with rfl | ⟨a,t,rfl⟩
  · exact ⟨num 0,fun i x h => Or.inr
      ⟨Diagonal.unique h (Assignment.nilValue i),Assignment.nilValue i⟩⟩
  obtain ⟨b,k⟩ := ih t (snd_lt_pair a t)
  refine ⟨pair (imageName a) b,?_⟩
  intro i x hx
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rw [Diagonal.unique hx (Assignment.first a t)]
    exact Or.inl (Assignment.first _ _)
  rw [Assignment.tail] at hx
  rw [Assignment.tail,Assignment.tail]
  exact k j x hx

namespace Table
variable (D : Table M)

structure Shift (D : Table M) : Prop where
  respects : ∀ x y, D.E x y → D.E (imageName x) (imageName y)
  base : D.E (num 1) (imageName (num 1))
  transfer : ∀ q e, WF q → ∃ f, ImageEnv e f ∧ (D.V (pair q e) ↔ D.V (pair q f))

namespace Shift
variable {D} (u : D.Shift)

def map (x : D.Domain) : D.Domain :=
  Quotient.lift (fun a => D.cls (imageName a))
    (fun a b h => D.eq_cls.mpr (u.respects a b h)) x

theorem atName (x : M) : u.map (D.cls x) = D.cls (imageName x) := rfl

theorem related {e f : M} (h : ImageEnv e f) : Related D.raw D.raw u.map e f := by
  intro i
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  rw [D.valueAt hx,u.atName]
  rcases h i x hx with eq|⟨rfl,p⟩
  · exact D.valueAt eq
  rw [D.valueAt p]
  exact D.eq_cls.mpr u.base

theorem elementary : Elementary D.raw D.raw u.map where
  assignments e := by
    obtain ⟨f,h⟩ := imageEnv e
    exact ⟨f,u.related h⟩
  transfer := by
    intro q e f wf r
    obtain ⟨g,h,k⟩ := u.transfer q e wf
    have s := u.related h
    have eq : D.raw.holds q g ↔ D.raw.holds q f :=
      D.reading.congr q (fun i => (s i).trans (r i).symm)
    exact (D.transfer wf e).trans (k.trans ((D.transfer wf g).symm.trans eq))

end Shift
end Table
#print axioms imageEnv
#print axioms Table.Shift.elementary
end LTF.TOPQUOT
