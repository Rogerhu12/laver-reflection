import LTF.CHOICE.Scope
import LTF.CHOICE.TapeCover

/-! A cumulative level indexed by a set x is the union of the power
sets of the levels of the members of x. Histories first define a partial
function. Replacement, applied only to this partial function on a cut of
a transitive cover, provides the graph needed at the next argument. -/
namespace LTF.CHOICE.Henkin.ZFData
open G Poset
variable {X : Type} {r : X → X → Prop}
variable {x y a b i j z t f g u v : X}

theorem induct (D : ZFData r) {P : X → Prop} (d : TypedPure r id P)
    (step : ∀ x, (∀ y, r y x → P y) → P x) (x : X) : P x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h,l⟩ := D.sets.rows.minimum (D.sep _ (.neg d)) (foundedW D.foundation x) no
  exact h (step a (fun b m => Classical.byContradiction (l b m)))

def Law (r : X → X → Prop) (f x u : X) :=
  (∀ a, r a x → ∃ v, Reads r f a v) ∧
  ∀ z, r z u ↔ ∃ a v, r a x ∧ Reads r f a v ∧ Sub r z v

def Trace (r : X → X → Prop) (f : X) := ∀ x u, Reads r f x u → Law r f x u
def LevelAt (r : X → X → Prop) (x u : X) := ∃ f, Trace r f ∧ Reads r f x u
def Levelled (r : X → X → Prop) (x : X) := ∃ u, LevelAt r x u

theorem subPure : Binary r (Sub r) := by
  intro Γ instScope a b ha hb
  unfold G.Sub
  apply TypedPure.all
  exact .imp (.mem .top (.wk ha)) (.mem .top (.wk hb))

theorem lawPure : Formula₃ r (Law r) := by
  intro Γ instScope f x u hf hx hu
  unfold Law
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk hx))
    apply TypedPure.ex
    exact TypedPure.reads (.wk (.wk hf)) (.wk .top) .top
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hu))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hx))))
    (.both (TypedPure.reads (.wk (.wk (.wk hf))) (.wk .top) .top)
      (subPure (.wk (.wk .top)) .top))

theorem tracePure : Unary r (Trace r) := by
  intro Γ instScope f hf
  unfold Trace
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (TypedPure.reads (.wk (.wk hf)) (.wk .top) .top)
    (lawPure (.wk (.wk hf)) (.wk .top) .top)

theorem levelPure : Binary r (LevelAt r) := by
  intro Γ instScope x u hx hu
  unfold LevelAt
  apply TypedPure.ex
  exact .both (tracePure .top) (TypedPure.reads .top (.wk hx) (.wk hu))

theorem levelledPure : TypedPure r id (Levelled r) := by
  unfold Levelled
  apply TypedPure.ex
  exact levelPure (.wk .root) .top

theorem below (h : LevelAt r x u) (m : r a x) : Levelled r a := by
  obtain ⟨f,l,k⟩ := h
  obtain ⟨v,t⟩ := (l _ _ k).1 _ m
  exact ⟨v,f,l,t⟩

variable (D : ZFData r)
include D

theorem unique (h : LevelAt r x u) (k : LevelAt r x v) : u = v := by
  obtain ⟨f,left,l⟩ := h
  obtain ⟨g,right,m⟩ := k
  let P := fun y => ∀ a b, Reads r f y a → Reads r g y b → a = b
  have dp : TypedPure r id P := by
    unfold P
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param f) (.wk (.wk .root)) (.wk .top))
      (.imp (TypedPure.reads (.param g) (.wk (.wk .root)) .top) (.eq (.wk .top) .top))
  suffices P x from this u v l m
  apply D.induct dp
  intro y ih a b ha hb
  obtain ⟨fl,hl⟩ := left _ _ ha
  obtain ⟨fr,hr⟩ := right _ _ hb
  apply D.ext
  intro z
  rw [hl,hr]
  constructor
  · rintro ⟨i,t,h,g,k⟩
    obtain ⟨w,rw⟩ := fr _ h
    exact ⟨i,w,h,rw,ih i h t w g rw ▸ k⟩
  rintro ⟨i,t,h,g,k⟩
  obtain ⟨w,rw⟩ := fl _ h
  exact ⟨i,w,h,rw,(ih i h w t rw g).symm ▸ k⟩

theorem member (h : LevelAt r x u) (z : X) :
    r z u ↔ ∃ a v, r a x ∧ LevelAt r a v ∧ Sub r z v := by
  obtain ⟨f,l,k⟩ := h
  obtain ⟨t,g⟩ := l x u k
  rw [g]
  constructor
  · rintro ⟨a,v,m,d,b⟩
    exact ⟨a,v,m,⟨f,l,d⟩,b⟩
  rintro ⟨a,v,m,d,b⟩
  obtain ⟨w,hw⟩ := t a m
  exact ⟨a,w,m,hw,D.unique d ⟨f,l,hw⟩ ▸ b⟩

theorem history (x : X) :
    ∃ f, Trace r f ∧ (∀ a v, Reads r f a v → LevelAt r a v) ∧
      ∀ a, r a x → ∀ v, LevelAt r a v → Reads r f a v := by
  obtain ⟨t,xt,closed⟩ := D.cover x
  obtain ⟨s,q⟩ := D.sep _ levelledPure t
  have functional : FunctionalOn r (LevelAt r) s := by
    intro a m
    obtain ⟨u,l⟩ := ((q a).mp m).2
    exact ⟨u,l,fun _ k => D.unique k l⟩
  obtain ⟨b,g⟩ := D.repl _ levelPure s functional
  obtain ⟨f,_,read⟩ := D.sets.pack (P := LevelAt r) levelPure s b
  have put : ∀ a u, r a t → LevelAt r a u → Reads r f a u := by
    intro a u m d
    have ma := (q a).mpr ⟨m,u,d⟩
    exact (read a u).mpr ⟨ma,(g u).mpr ⟨a,ma,d⟩,d⟩
  refine ⟨f,?_,fun a u m => ((read a u).mp m).2.2,
    fun a m v d => put a v (closed _ xt a m) d⟩
  intro a u e
  obtain ⟨ma,_,h⟩ := (read a u).mp e
  have low := ((q a).mp ma).1
  constructor
  · intro i m
    obtain ⟨v,l⟩ := below h m
    exact ⟨v,put i v (closed _ low _ m) l⟩
  intro z
  rw [D.member h]
  constructor
  · rintro ⟨i,v,m,l,k⟩
    exact ⟨i,v,m,put _ _ (closed _ low _ m) l,k⟩
  rintro ⟨i,v,m,l,k⟩
  exact ⟨i,v,m,((read _ _).mp l).2.2,k⟩

theorem gather (x : X) (prev : ∀ a, r a x → Levelled r a) :
    ∃ u, ∀ z, r z u ↔ ∃ a v, r a x ∧ LevelAt r a v ∧ Sub r z v := by
  let F := fun a b => ∃ v, LevelAt r a v ∧ ∀ z, r z b ↔ Sub r z v
  have d : Binary r F := by
    intro Γ instScope a b ha hb
    unfold F
    apply TypedPure.ex
    apply TypedPure.both (levelPure (.wk ha) .top)
    apply TypedPure.all
    exact .iff' (.mem .top (.wk (.wk hb))) (subPure .top (.wk .top))
  have functional : FunctionalOn r F x := by
    intro a ma
    obtain ⟨v,h⟩ := prev a ma
    obtain ⟨b,l⟩ := D.power v
    refine ⟨b,⟨v,h,l⟩,?_⟩
    rintro c ⟨w,k,m⟩
    have eq := D.unique k h
    subst w
    exact D.ext c b (fun z => (m z).trans (l z).symm)
  obtain ⟨b,h⟩ := D.repl _ d x functional
  obtain ⟨u,g⟩ := D.union b
  refine ⟨u,?_⟩
  intro z
  rw [g]
  constructor
  · rintro ⟨p,m,l⟩
    obtain ⟨a,ma,v,k,t⟩ := (h p).mp m
    exact ⟨a,v,ma,k,(t z).mp l⟩
  rintro ⟨a,v,ma,k,t⟩
  obtain ⟨p,d⟩ := D.power v
  exact ⟨p,(h p).mpr ⟨a,ma,v,k,d⟩,(d z).mpr t⟩

#print axioms history
#print axioms gather
end LTF.CHOICE.Henkin.ZFData
