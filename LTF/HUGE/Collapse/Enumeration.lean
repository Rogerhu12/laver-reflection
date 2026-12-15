import LTF.HUGE.Collapse.Unused

/-! A set that admits no injection from the ordinal t is the range
of a graph on an ordinal below t. This bounded comparison avoids a
global well-ordering theorem or any external choice of enumerators. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

open LTF.CHOICE.Recursion
variable {A g w : X}

theorem Kit.run (Z : Kit r) {R : X → X → X → Prop} (p : Rule r R) (h : Closed r t) :
    ∃ b f, MapsTo r f t b ∧ ∀ x y, Reads r f x y → R x f y := by
  have d : D2 r (Computes r R) := computesPure p
  obtain ⟨b,f,m,u⟩ := Z.collect t d (fun x _ => recursion Z.B p x)
  refine ⟨b,f,m,?_⟩
  intro x y e
  obtain ⟨g,v,w⟩ := u x y e
  obtain ⟨s,j⟩ := v _ _ w
  refine p.localEq ?_ j
  intro i l z
  constructor
  · intro n
    obtain ⟨q,a,_⟩ := read m (h _ (key m e) i l)
    have eq := Recursion.unique Z.B p ⟨g,v,n⟩ (u i q a)
    exact eq.symm ▸ a
  · intro n
    obtain ⟨q,a⟩ := s i l
    have eq := Recursion.unique Z.B p ⟨g,v,a⟩ (u i z n)
    exact eq ▸ a

def Onto (r : X → X → Prop) (f a b : X) :=
  MapsTo r f a b ∧ ∀ y, r y b → ∃ i, r i a ∧ Reads r f i y

theorem ontoDef : D3 r (Onto r) := by
  intro Γ sc f a b i j k
  unfold Onto
  apply TypedPure.both (pMap i j k)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk k))
  apply TypedPure.ex
  exact .both (.mem .top (.wk (.wk j))) (.reads (.wk (.wk i)) .top (.wk .top))

def Enumerated (r : X → X → Prop) (t A : X) :=
  ∃ a f, r a t ∧ Onto r f a A

theorem enumDef : D2 r (Enumerated r) := by
  intro Γ sc t A i j
  unfold Enumerated
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk i))) (ontoDef .top (.wk .top) (.wk (.wk j)))

theorem Kit.restrict (Z : Kit r) (m : MapsTo r f a b) (s : Sub r i a)
    (o : ∀ y, r y b → ∃ x, r x i ∧ Reads r f x y) :
    ∃ g, Onto r g i b := by
  have d : D2 r (Reads r f) := fun u v => .reads (par f) u v
  obtain ⟨g,n,j⟩ := Z.build i b d (fun _ _ _ e => value m e)
    (fun x h => m.2.1 x (s x h))
  refine ⟨g,n,?_⟩
  intro y h
  obtain ⟨x,l,e⟩ := o y h
  exact ⟨x,l,(j _ _).mpr ⟨l,e⟩⟩

theorem Small.enumerate (p : Small r t A) (Z : Kit r) (ord : Ordinal r t)
    (ne : ∃ w, r w t) : Enumerated r t A := by
  by_cases h : ∃ d, r d A
  · obtain ⟨d,hd⟩ := h
    obtain ⟨c,choice⟩ := Z.picker A
    obtain ⟨B,f,m,law⟩ := Z.run (choice.rule Z d) ord.1
    have fa : MapsTo r f t A :=
      ⟨m.1,m.2.1,fun x y e => ((law x y e).member choice hd).1⟩
    have stop : ∀ i, r i t → ∀ j, r j i → ∀ y, Reads r f i y → Reads r f j y →
        Enumerated r t A := by
      intro i l j ji y u v
      have onto := ((law i y u).member choice hd).2 ⟨j,ji,v⟩
      obtain ⟨g,o⟩ := Z.restrict fa (ord.1 i l) onto
      exact ⟨i,g,l,o⟩
    apply Classical.byContradiction
    intro no
    apply p
    refine ⟨f,fa,?_⟩
    intro i j y u v
    rcases ord.2.2 i j (key m u) (key m v) with e|e|e
    · exact e
    · exact False.elim (no (stop j (key m v) i e y v u))
    exact False.elim (no (stop i (key m u) j e y u v))
  obtain ⟨o,e⟩ := Z.empty
  have oo : Ordinal r o := ⟨fun i h => False.elim (e i h),
    fun i h => False.elim (e i h),fun i _ h => False.elim (e i h)⟩
  have l : r o t := by
    rcases Z.B.compareOrd oo ord with eq|s|s
    · obtain ⟨w,u⟩ := ne
      exact False.elim (e w (eq.symm ▸ u))
    · exact s
    exact False.elim (e _ s)
  refine ⟨o,o,l,⟨fun q m => False.elim (e q m),fun i m => False.elim (e i m),?_⟩,?_⟩
  · rintro _ _ ⟨u,m,_⟩
    exact False.elim (e u m)
  exact fun y m => False.elim (h ⟨y,m⟩)

#print axioms Kit.run
#print axioms Small.enumerate
end LTF.HUGE.Standard.Collapse
