import LTF.CHOICE.Scope
import LTF.CHOICE.TapePanels
import LTF.CHOICE.CollapseRegular

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G (Sub)
variable {A l : X}

theorem boundedImage {R : X → X → Prop} (d : Collapse.Formula r R)
    (lim : G.Limit r l) (stage : G.RankStage r l A) (tr : G.Closed r A)
    {a : {z // r z A}} (reg : Collapse.RegularOn r a.val l)
    (h : G.FunctionalOn (fun x y : {z // r z A} => r x.val y.val)
      (fun x y => R x.val y.val) a) (B : Base r) :
    G.Row (fun x y : {z // r z A} => r x.val y.val)
      (G.ImageOf (fun x y : {z // r z A} => r x.val y.val)
        (fun x y => R x.val y.val) a) := by
  obtain ⟨L,H,step,_,total,top,levels⟩ := stage
  let P := fun i j => ∃ y V, r y A ∧ R i y ∧ Reads r H j V ∧ Sub r y V
  have dp : Collapse.Formula r P := by
    intro Γ instScope i j hi hj
    unfold P
    apply TypedPure.ex
    apply TypedPure.ex
    refine .both (.mem (.wk .top) (.param A)) (.both (d (.wk (.wk hi)) (.wk .top))
      (.both (TypedPure.reads (.param H) (.wk (.wk hj)) .top) ?_))
    unfold G.Sub
    apply TypedPure.all
    exact .imp (.mem .top (.wk (.wk .top))) (.mem .top (.wk .top))
  have all : ∀ i, r i a.val → ∃ j, r j l ∧ P i j := by
    intro i m
    obtain ⟨y,k,_⟩ := h ⟨i,tr _ a.property _ m⟩ m
    obtain ⟨j,V,low,entry,sub⟩ := (levels _ _ top _).mp y.property
    exact ⟨j,low,y.val,V,y.property,k,entry,sub⟩
  obtain ⟨b,k,u⟩ := reg.uniform B.toSets lim.1 dp all
  obtain ⟨V,g,_⟩ := total b ((step b).mpr (.inl k))
  let Q := fun y => ∃ i, r i a.val ∧ R i y
  have dq : TypedPure r id Q := by
    unfold Q
    apply TypedPure.ex
    exact .both (.mem .top (.param _)) (d .top (.wk .root))
  obtain ⟨t,m⟩ := B.sep _ dq V
  have low : r t A := (levels _ _ top t).mpr ⟨b,V,k,g,fun z l => ((m z).mp l).1⟩
  refine ⟨⟨t,low⟩,?_⟩
  intro y
  constructor
  · intro hit
    obtain ⟨_,i,ma,d⟩ := (m y.val).mp hit
    exact ⟨⟨i,tr _ a.property _ ma⟩,ma,d⟩
  rintro ⟨i,mi,hit⟩
  refine (m y.val).mpr ⟨?_,i.val,mi,hit⟩
  obtain ⟨j,small,z,W,mz,tz,v,sub⟩ := u i.val mi
  obtain ⟨w,_,unique⟩ := h i mi
  have eq : y = ⟨z,mz⟩ := (unique y hit).trans (unique ⟨z,mz⟩ tz).symm
  rw [eq]
  exact (levels _ _ g z).mpr ⟨j,W,small,v,sub⟩

variable (A) (x₀ : {z // r z A})

theorem segmentSlice {p : M} (w : LA2.Checker.WF p) (e : M)
    (full : ∀ x, r x A → ∀ y, Sub r y x → r y A) :
    G.Slice (D.world A x₀).mem ((D.world A x₀).test p e) := by
  obtain ⟨P,d,h⟩ := D.expressTest A x₀ w e
  intro a
  obtain ⟨b,g⟩ := D.base.sep _ d a.val
  have m : r b A := full _ a.property b (fun z u => ((g z).mp u).1)
  exact ⟨⟨b,m⟩,fun z => (g z.val).trans (and_congr Iff.rfl (h z).symm)⟩

theorem segmentImage {p : M} (w : LA2.Checker.WF p) (e : M)
    (lim : G.Limit r l) (stage : G.RankStage r l A) (tr : G.Closed r A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l)
    (a : {z // r z A}) (h : G.FunctionalOn (D.world A x₀).mem
      ((D.world A x₀).binary p e) a) :
    G.Row (D.world A x₀).mem (G.ImageOf (D.world A x₀).mem ((D.world A x₀).binary p e) a) := by
  obtain ⟨R,d,g⟩ := D.expressBinary A x₀ w e
  have eq : (D.world A x₀).binary p e = fun x y => R x.val y.val :=
    funext fun x => funext fun y => propext (g x y)
  rw [eq] at h ⊢
  exact boundedImage d lim stage tr (reg _ a.property) h D.base

#print axioms segmentSlice
#print axioms segmentImage
end LTF.CHOICE.TapeModel.Data
