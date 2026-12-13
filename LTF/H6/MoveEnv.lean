import LTF.H6.GraphOrder
import LTF.H6.Assignment
import LTF.H6.Tower

/-!
# Moving an entire assignment

The assignment code and the indices may both be nonstandard. Use the
least code with no image for a total definable relation which fixes the
default. The lift has these properties on all codes. Its graph on one
level is obtained by imposing admissibility only at the end.
-/
namespace LTF.H6.Assignment
open LTF.A.Model
open Diagonal (Lookup unique existsLookup)

variable {M : Type} [Ops M] [IsPA M]

/-- The image of a cons is built from an image of its head and a
simultaneous image of all lookups in its shorter tail. -/
theorem mapLookup {R : M → M → Prop} (d : Definable₂ R)
    (total : ∀ x, ∃ y, R x y) (fixed : R (num 1) (num 1)) (e : M) :
    ∃ v, ∀ i x y, Lookup e i x → Lookup v i y → R x y := by
  let P := fun w => ∃ v, ∀ i x y, Lookup w i x → Lookup v i y → R x y
  have dp : Definable (fun w => ¬ P w) := by
    unfold Definable P
    apply dp_not
    apply dp_ex
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dpLookup <;> definable
    apply dp_imp
    · apply dpLookup <;> definable
    apply app₂ d <;> definable
  apply Classical.byContradiction
  intro ne
  obtain ⟨w,bad,minimal⟩ := Names.least dp e ne
  apply bad
  rcases H.zero_or_pair w with rfl | ⟨a,t,rfl⟩
  · refine ⟨num 0,?_⟩
    intro i x y hx hy
    rw [unique hx (nilValue i),unique hy (nilValue i)]
    exact fixed
  · have pt : P t := Classical.byContradiction (minimal t (snd_lt_pair a t))
    obtain ⟨v,hv⟩ := pt
    obtain ⟨b,f⟩ := total a
    refine ⟨pair b v,?_⟩
    intro i x y hx hy
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · rw [unique hx (first a t),unique hy (first b v)]
      exact f
    · exact hv j x y ((tail a t j x).mp hx) ((tail b v j y).mp hy)

private theorem fixedDefault : Names.target (num 1 : M) (num 1) := by
  have e : Names.ord (num 0 : M) (num 0) = num 1 := by
    rw [Names.numeral_label,pair,pow_zero,one_mul,S,mul_zero,zero_add]
  obtain ⟨u,r⟩ := Names.target_total (num 1 : M)
  have eu := ((Names.target_num r (num 0)).mp e.symm).trans e
  rw [eu] at r
  exact r

/-- One admissible assignment in the next layer reads the image of
every name along the same graph, even outside the written support. -/
theorem moveEnv {h e : M} (d : Admissible (Tower.names h) e) :
    ∃ v, Admissible (Tower.names (S h)) v ∧
      ∀ i x y, Lookup e i x → Lookup v i y →
        G.Reads Names.mem (Names.graph h) x y := by
  have dt : Definable₂ (Names.target (M := M)) :=
    FiniteGraph.defRel (Names.Code.targetF (.var 0) (.var 1))
      (fun ρ => Names.Code.sat_target ρ _ _)
  obtain ⟨v,f⟩ := mapLookup dt Names.target_total fixedDefault e
  refine ⟨v,?_,?_⟩
  · intro i y hy
    obtain ⟨x,hx⟩ := existsLookup e i
    exact Names.target_domain (d i x hx) (f i x y hx hy)
  · intro i x y hx hy
    exact Names.graph_eq.mpr ⟨d i x hx,f i x y hx hy⟩

#print axioms mapLookup
#print axioms moveEnv

end LTF.H6.Assignment
