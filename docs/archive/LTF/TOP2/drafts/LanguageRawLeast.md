import LTF.TOP3.FullLaws
import LTF.TOP3.NameFoundation

/-!
# An internal minimum for every definable family of admitted labels

Use grade first. In grade zero prefer ordinals to bags and compare
the two coordinates of an ordinal in order. A bag that has no
ordinal in the family needs only the ordinary PA order on codes.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Minimum
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Names (Depth)
open LTF.H6.Names (ord bag mem mem_ord mem_bag least)
variable {M : Type} [Ops M] [IsPA M] {s t h b m u v d i j k r x y z a w n : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {p : Env.Finite P b} {D : M → Prop}

private theorem old (dp : Definable D)
    (ok : ∀ z, D z → Depth u u z) (hit : D x) :
    ∃ y, D y ∧ ∀ z, mem z y → ¬ D z := by
  by_cases any : ∃ i k, D (ord i k)
  · obtain ⟨a,b,f⟩ := any
    let Q := fun i => ∃ k, D (ord i k)
    have dq : Definable Q := by
      unfold Definable Q ord
      apply dp_ex
      exact app₁ dp (dt_pair (dt_mul (dt_const _) (dt_var 1)) (dt_var 0))
    obtain ⟨i,⟨k,g⟩,l⟩ := least dq a ⟨b,f⟩
    have dr : Definable (fun j => D (ord i j)) :=
      app₁ dp (dt_pair (dt_const (mul (num 2) i)) (dt_var 0))
    obtain ⟨j,r,t⟩ := least dr k g
    refine ⟨_,r,?_⟩
    intro z h e
    obtain ⟨v,w,rfl,p⟩ := mem_ord.mp h
    rcases p with b|⟨rfl,b⟩
    · exact l v b ⟨w,e⟩
    exact t w b e
  obtain ⟨z,h,low⟩ := least dp x hit
  refine ⟨z,h,?_⟩
  rcases (ok _ h).view with ⟨i,k,rfl,_⟩|⟨e,d,rfl,_⟩
  · exact (any ⟨i,k,h⟩).elim
  exact fun y m e => low y (Names.child (mem_bag.mp m)) e

theorem rawLeast (G : Graded P raw rank m)
    (dp : Definable D) (ok : ∀ z, D z → P.ok u z) (hit : D x) :
    ∃ y, D y ∧ ∀ z, raw u z y → ¬ D z := by
  let Q := fun n => ∃ y, D y ∧ rank y = n
  have dq : Definable Q := by
    unfold Definable Q
    apply dp_ex
    exact dp_and (app₁ dp (dt_var 0))
      (app₂ (R := fun y v => rank y = v) G.grades.graph (dt_var 0) (dt_var 1))
  obtain ⟨i,⟨y,e,f⟩,l⟩ := least dq (rank x) ⟨x,hit,rfl⟩
  rcases zero_le i with pos|eq
  · refine ⟨y,e,?_⟩
    intro z edge inD
    subst i
    exact l _ (G.grades.down (ok _ e) edge pos) ⟨z,inD,rfl⟩
  let B := fun z => D z ∧ rank z = num 0
  have db : Definable B := by
    unfold Definable B
    exact dp_and (app₁ dp (dt_var 0))
      (app₂ (R := fun z v => rank z = v) G.grades.graph (dt_var 0) (dt_const _))
  have depth (z) (a : B z) : Depth u u z := (G.base.first.mp ⟨ok _ a.1,a.2⟩).2
  obtain ⟨w,⟨dw,zero⟩,none⟩ := old db depth (x := y) ⟨e,f.trans eq.symm⟩
  have atW := ok _ dw
  have ground := G.base.first.mp ⟨atW,zero⟩
  exact ⟨w,dw,fun z edge h =>
    none z ((G.base.entry ground z).mp edge).2 ⟨h,G.grades.base atW edge zero⟩⟩

#print axioms rawLeast
end LTF.TOP3.Command.Heredity.Expiry.Minimum
