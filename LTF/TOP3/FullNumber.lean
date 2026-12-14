import LTF.TOP3.FullLaws
import LTF.TOP3.LookNumeral

/-! Full matching preserves the existence of downward paths at
their current coordinate, including nonstandard path lengths. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q d H X w x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}


open Names (Ok beta)

variable (G : Graded P raw rank m)
include G

theorem Full.path (base : le h s) (e : Full p raw u x y) (n : M) :
    Look.path raw u x n → Look.path raw u y n := by
  let Q := fun i => ∀ x y, Full p raw u x y →
    Look.path raw u x i → Look.path raw u y i
  have dp : Definable Q := by
    have d := Look.pathGraph G.context.rows
    unfold Definable Q
    apply dp_all
    apply dp_all
    apply dp_imp ((fullDef G p).dp (dt_const u) (dt_var 1) (dt_var 0))
    exact dp_imp (app₄ (R := fun u x i (_ : M) => Look.path raw u x i) d
      (dt_const u) (dt_var 1) (dt_var 2) (dt_const u))
      (app₄ (R := fun u x i (_ : M) => Look.path raw u x i) d
      (dt_const u) (dt_var 0) (dt_var 2) (dt_const u))
  suffices Q n from this x y e
  apply induction_on n dp
  · exact fun _ _ _ _ => Look.pathZero ..
  intro i ih x y eq yes
  obtain ⟨a,r,t⟩ := Look.pathStep.mp yes
  obtain ⟨z,w,k⟩ := (eq.now base).1 a r
  exact Look.pathStep.mpr ⟨z,w,ih _ _ k t⟩

theorem Full.beta (base : le h s) (a : Ok s u (Names.beta i)) (b : Ok s u (Names.beta j))
    (e : Full p raw u (Names.beta i) (Names.beta j)) : i = j := by
  have k := Look.betaPath G.context.rows G.base a
  have l := Look.betaPath G.context.rows G.base b
  have f := (l i).mp (Full.path G base e i ((k i).mpr (le_refl _)))
  have g := (k j).mp (Full.path G base (Full.rev G e) j ((l j).mpr (le_refl _)))
  exact le_antisymm f g

theorem numeralUnique (base : le h s) (a : Ok s u (beta i)) (b : Ok s u (beta j))
    (e : Full p raw u x (beta i)) (f : Full p raw u x (beta j)) : i = j :=
  Full.beta G base a b (Full.chain G (Full.rev G e) f)

theorem presentBeta (a : Ok s u (beta j)) :
    presentIn p raw u x (beta j) ↔ ∃ i, lt i j ∧ Full p raw u x (beta i) := by
  constructor
  · rintro ⟨z,t,e⟩
    obtain ⟨i,h,rfl⟩ := (Look.betaEdge G.base a).mp t
    exact ⟨i,h,e⟩
  rintro ⟨i,h,e⟩
  exact ⟨_,(Look.betaEdge G.base a).mpr ⟨i,h,rfl⟩,e⟩

theorem presentedBelow (base : le h s) (a : Ok s u (beta i)) (b : Ok s u (beta j))
    (e : Full p raw u x (beta i)) (f : Full p raw u y (beta j)) :
    presentIn p raw u x y ↔ lt i j := by
  constructor
  · intro q
    have w := presentCongr G base (fullSelf G p e.unpack.2.1) f q
    obtain ⟨k,t,z⟩ := (presentBeta G b).mp w
    rwa [numeralUnique G base a (Look.betaBelow b t) e z]
  intro l
  exact presentCongr G base (fullSelf G p e.unpack.2.1) (Full.rev G f)
    ((presentBeta G b).mpr ⟨i,l,e⟩)

#print axioms Full.beta
#print axioms presentedBelow
end LTF.TOP3.Command.Heredity.Expiry
