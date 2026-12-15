import LTF.CHOICE.Scope
import LTF.CHOICE.TapeOrdinals

namespace LTF.CHOICE.Base
open G Poset
variable {X : Type} {r : X → X → Prop} (B : Base r)
variable {a b c i j x y z u v t V W f g : X}

def Gather (r P : X → X → Prop) (x f y : X) :=
  ∀ z, r z y ↔ ∃ i b, r i x ∧ Reads r f i b ∧ P z b

theorem gatherPure {P : X → X → Prop} (d : Binary r P) : Formula₃ r (Gather r P) := by
  intro Γ instScope x f y hx hf hy
  unfold Gather
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hy))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hx))))
    (.both (TypedPure.reads (.wk (.wk (.wk hf))) (.wk .top) .top)
      (d (.wk (.wk .top)) .top))

include B in
theorem gatherRule {P : X → X → Prop} (d : Binary r P)
    (low : ∀ t, Closed r t → ∀ b, r b t → ∀ z, P z b → Sub r z t) :
    Recursion.Rule r (Gather r P) where
  pure := gatherPure d
  localEq := by
    intro x f g y e k z
    apply (k z).trans
    exact exists_congr fun i => exists_congr fun b => and_congr_right fun m =>
      and_congr (e i m b) Iff.rfl
  single := fun l k => B.ext _ _ (fun z => (l z).trans (k z).symm)
  total := by
    intro x f _
    obtain ⟨t,h,c⟩ := B.rows.cover f
    obtain ⟨u,e⟩ := B.power t
    let Q := fun z => ∃ i b, r i x ∧ Reads r f i b ∧ P z b
    have q : TypedPure r id Q := by
      unfold Q
      apply TypedPure.ex
      apply TypedPure.ex
      exact .both (.mem (.wk .top) (.param x))
        (.both (TypedPure.reads (.param f) (.wk .top) .top) (d (.wk (.wk .root)) .top))
    obtain ⟨y,g⟩ := B.sep _ q u
    refine ⟨y,fun z => (g z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
    obtain ⟨i,b,_,⟨p,m,a,l,_,s,v⟩,bnd⟩ := k
    have pt := c _ h _ m
    have lt := c _ pt l ((v l).mpr (.inr rfl))
    exact (e z).mpr (low t c b (c l lt b ((s b).mpr (.inr rfl))) z bnd)

def Lower (r : X → X → Prop) (z b : X) := r z b ∨ z = b

theorem lowerPure : Binary r (Lower r) :=
  fun hz hb => .either (.mem hz hb) (.eq hz hb)

include B in
theorem rankRule : Recursion.Rule r (Gather r (Lower r)) := by
  apply B.gatherRule lowerPure
  intro t c b m z k i h
  rcases k with l|rfl
  · exact c _ (c _ m z l) i h
  exact c _ m i h

include B in
theorem stageRule : Recursion.Rule r (Gather r (Sub r)) :=
  B.gatherRule subPure (fun _ c _ m _ h i k => c _ m i (h i k))

noncomputable def result {P : X → X → Prop} (d : Recursion.Rule r (Gather r P)) (x : X) :=
  Classical.choose (Recursion.recursion B d x)

theorem computed {P : X → X → Prop} (d : Recursion.Rule r (Gather r P)) (x : X) :
    Recursion.Computes r (Gather r P) x (B.result d x) :=
  Classical.choose_spec (Recursion.recursion B d x)

theorem resultDef {P : X → X → Prop} (d : Recursion.Rule r (Gather r P)) :
    Binary r (fun x y => B.result d x = y) := by
  intro Γ instScope x y hx hy
  have eq (x y : X) : B.result d x = y ↔ Recursion.Computes r (Gather r P) x y :=
    ⟨fun e => e ▸ B.computed d x,fun h => Recursion.unique B d (B.computed d x) h⟩
  simp only [eq]
  exact Recursion.computesPure d hx hy

theorem resultAt {P : X → X → Prop} (d : Recursion.Rule r (Gather r P)) (x z : X) :
    r z (B.result d x) ↔ ∃ i, r i x ∧ P z (B.result d i) := by
  obtain ⟨f,h,g⟩ := B.computed d x
  apply ((h x _ g).2 z).trans
  constructor
  · rintro ⟨i,b,m,e,k⟩
    have eq := Recursion.unique B d (B.computed d i) ⟨f,h,e⟩
    exact ⟨i,m,eq.symm ▸ k⟩
  rintro ⟨i,m,k⟩
  obtain ⟨b,e⟩ := (h x _ g).1 i m
  have eq := Recursion.unique B d (B.computed d i) ⟨f,h,e⟩
  exact ⟨i,b,m,e,eq ▸ k⟩

noncomputable def rank := B.result B.rankRule
noncomputable def stage := B.result B.stageRule

theorem rankDef : Binary r (fun x y => B.rank x = y) := B.resultDef B.rankRule
theorem stageDef : Binary r (fun x y => B.stage x = y) := B.resultDef B.stageRule

theorem rankFormula (x z : X) : r z (B.rank x) ↔ ∃ i, r i x ∧ (r z (B.rank i) ∨ z = B.rank i) :=
  B.resultAt B.rankRule x z

theorem stageFormula (a z : X) : r z (B.stage a) ↔ ∃ i, r i a ∧ Sub r z (B.stage i) :=
  B.resultAt B.stageRule a z

theorem rankMem (m : r x y) : r (B.rank x) (B.rank y) :=
  (B.rankFormula y _).mpr ⟨x,m,.inr rfl⟩

#print axioms rankFormula
#print axioms stageFormula
end LTF.CHOICE.Base
