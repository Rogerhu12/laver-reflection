import LTF.TOPBACK.Presentation

/-! Definability of the Kuratowski pair, a graph entry, the domain
through a named index, and one step of the graph iteration. Names of
fixed parameters are chosen only on the exterior of the PA induction. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]

open LTF.TOP3.Critical (Through Step)

namespace Presentation
variable (A : Presentation M X)

def Ternary (R : X → X → X → Prop) :=
  Definable₄ (fun a b c (_ : M) => R (A.read a) (A.read b) (A.read c))

theorem ternary {R : X → X → X → Prop} (g : A.Ternary R)
    {n : Nat} {a b c : (Fin n → M) → M} (u : DT a) (v : DT b) (w : DT c) :
    DP (fun σ => R (A.read (a σ)) (A.read (b σ)) (A.read (c σ))) :=
  app₄ (R := fun a b c (_ : M) => R (A.read a) (A.read b) (A.read c))
    (l := fun _ => num 0) g u v w (dt_const _)

theorem doubleDef : A.Ternary (B.ArithGraph.Doubleton A.mem) := by
  unfold Ternary Definable₄ B.ArithGraph.Doubleton
  simp only [A.allNames]
  apply dp_all
  exact dp_iff (app₂ A.edgeDef (dt_var 0) (dt_var 1))
    (dp_or (app₂ A.sameDef (dt_var 0) (dt_var 2)) (app₂ A.sameDef (dt_var 0) (dt_var 3)))

theorem pairDef : A.Ternary (Pair A.mem) := by
  unfold Ternary Definable₄ Pair
  simp only [A.someName]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply A.ternary A.doubleDef <;> apply dt_var
  apply dp_and <;> apply A.ternary A.doubleDef <;> apply dt_var

theorem entryDef : A.Ternary (Entry A.mem) := by
  unfold Ternary Definable₄ Entry
  simp only [A.someName]
  apply dp_ex
  apply dp_and
  · apply app₂ A.edgeDef <;> apply dt_var
  apply A.ternary A.pairDef <;> apply dt_var

private theorem unpack (i l f : X) :
    Through A.mem i l f ↔
      (∀ p, A.mem p f → ∃ k b, (A.mem k i ∨ k = i) ∧ Pair A.mem p k b) ∧
      (∀ k, (A.mem k i ∨ k = i) → ∃ b, Entry A.mem f k b ∧
        ∀ v, Entry A.mem f k v → b = v) ∧
      ∀ k b, Entry A.mem f k b → A.mem b l :=
  ⟨fun h => ⟨h.pairs,h.total,h.range⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem throughDef (l : X) :
    Definable₂ (fun i f => Through A.mem (A.read i) l (A.read f)) := by
  obtain ⟨z,rfl⟩ := A.onto l
  unfold Definable₂
  simp only [A.unpack,A.allNames,A.someName]
  repeat' first
    | apply A.ternary A.pairDef
    | apply A.ternary A.entryDef
    | apply app₂ A.edgeDef
    | apply app₂ A.sameDef
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dt_var
    | apply dt_const

theorem stepDef (e : X) :
    Definable₂ (fun f i => Step A.mem (A.read f) e (A.read i)) := by
  obtain ⟨z,rfl⟩ := A.onto e
  unfold Definable₂ Step
  simp only [A.someName]
  repeat' first
    | apply A.ternary A.entryDef
    | apply app₂ A.succDef
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem closedDef : Definable (fun i => G.Closed A.mem (A.read i)) := by
  unfold Definable G.Closed
  simp only [A.allNames]
  repeat' first
    | apply app₂ A.edgeDef
    | apply dp_all
    | apply dp_imp
    | apply dt_var

end Presentation
#print axioms Presentation.throughDef
#print axioms Presentation.stepDef
end LTF.TOPBACK
