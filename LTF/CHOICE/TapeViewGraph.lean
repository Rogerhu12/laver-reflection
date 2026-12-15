import LTF.CHOICE.Scope
import LTF.CHOICE.Vaught
import LTF.CHOICE.TapeViewTruth
import LTF.CHOICE.CollapseNames

namespace LTF.CHOICE.Collapse
open G Valuation
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {k m : X → Y} {l : Y → Z} {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s}
  {H : P.Cond → Prop} {K : Q.Cond → Prop}

theorem Restricted.evalAt (g : Restricted r s k m) (B : Base t)
    (N : Initial r s k) (L : Initial s t l)
    (C : P.Context H) (D : Q.Context K)
    {i : C.Universe → Z} {j : D.Universe → Z} {h : C.Universe → D.Universe}
    (I : Initial C.mem t i) (J : Initial D.mem t j)
    (E : Elementary C.mem D.mem h) (names : ∀ a, h (C.eval a) = D.eval (m a))
    {F G : Z} (left : ∀ a, i (C.eval a) = val B F (l (k a)))
    (right : ∀ b, j (D.eval b) = val B G (l b)) (V : C.Universe) :
    ∃ e, MapsTo t e (i V) (j (h V)) ∧ ∀ x, C.mem x V → Reads t e (i x) (j (h x)) := by
  obtain ⟨U,bound⟩ := nameCover C V
  obtain ⟨f,read⟩ := g U
  let R := fun x y => ∃ a b, t a (l (k U)) ∧ Reads t (l f) a b ∧
    val B F a = x ∧ val B G b = y
  have dp : Formula t R := by
    intro Γ instScope x y hx hy
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param _))
      (.both (TypedPure.reads (.param _) (.wk .top) .top)
        (.both (valDef B F (.wk .top) (.wk (.wk hx))) (valDef B G .top (.wk (.wk hy)))))
  have forward (x) (mx : C.mem x V) : R (i x) (j (h x)) := by
    obtain ⟨a,ma,rfl⟩ := bound x mx
    rw [names]
    exact ⟨_,_,(L.edge _ _).mp ((N.edge _ _).mp ma),L.read_up ((read a ma _).mpr rfl),
      (left a).symm,(right _).symm⟩
  have back (x y) (e : R (i x) y) : j (h x) = y := by
    obtain ⟨a,b,ma,u,v,z⟩ := e
    obtain ⟨a',b',rfl,rfl,q⟩ := oldEntry L u
    obtain ⟨c,mc,rfl⟩ := (initialTrace N _ _).mp ((L.edge _ _).mpr ma)
    have he := I.inject _ _ ((left c).trans v)
    rw [← he,names,(read c mc b').mp q,right]
    exact z
  have edge x (mx : C.mem x V) := (J.edge _ _).mp ((E.mem x V).mp mx)
  have total (x) (mx : t x (i V)) : ∃ y, t y (j (h V)) ∧ R x y := by
    obtain ⟨a,ma,rfl⟩ := (initialTrace I _ _).mp mx
    exact ⟨_,edge a ma,forward _ ma⟩
  obtain ⟨e,u,v⟩ := B.toSets.collect dp total (by
    intro x mx y z _ _ ry rz
    obtain ⟨a,rfl⟩ := I.down _ _ mx
    exact (back a y ry).symm.trans (back a z rz))
  exact ⟨e,u,fun x m => (v _ _).mpr ⟨(I.edge _ _).mp m,edge x m,forward x m⟩⟩

#print axioms Restricted.evalAt
end LTF.CHOICE.Collapse
