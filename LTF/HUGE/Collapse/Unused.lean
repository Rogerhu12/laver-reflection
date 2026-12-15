import LTF.HUGE.Collapse.Small

/-! A choice function on the nonempty subsets of A yields a recursion:
take the chosen unused element, or a fixed member after exhaustion.
The recursion theorem uses internal histories, also when the presenting
membership relation has external descending chains. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

open LTF.CHOICE.Recursion
variable {A h g S : X}

def Picker (r : X → X → Prop) (A c : X) :=
  ∀ S, Sub r S A → ¬ EmptyAt r S → ∃ y, Reads r c S y ∧ r y S ∧
    ∀ z, Reads r c S z → z = y

theorem Kit.picker (Z : Kit r) (A : X) : ∃ c, Picker r A c := by
  obtain ⟨P,p⟩ := Z.power A
  have q : D1 r (fun S => ¬ EmptyAt r S) := fun w => .neg (pEmpty w)
  obtain ⟨D,d⟩ := Z.cut P (P := fun S => ¬ EmptyAt r S) q
  have tot : ∀ S, r S D → ∃ y, r y S := by
    intro S h
    apply Classical.byContradiction
    exact fun n => ((d S).mp h).2 (fun y m => n ⟨y,m⟩)
  obtain ⟨c,u,v⟩ := Z.choice D tot
  refine ⟨c,?_⟩
  intro S s l
  have m := (d S).mpr ⟨(p S).mpr s,l⟩
  obtain ⟨y,e,j⟩ := u S m
  exact ⟨y,e,v S m y e,j⟩

def Unused (r : X → X → Prop) (A x f S : X) :=
  ∀ y, r y S ↔ r y A ∧ ¬ ∃ i, r i x ∧ Reads r f i y

def NextPick (r : X → X → Prop) (A c d x f y : X) :=
  ∃ S, Unused r A x f S ∧ ((EmptyAt r S ∧ y = d) ∨ (¬ EmptyAt r S ∧ Reads r c S y))

theorem unusedDef : D3 r (Unused r A) := by
  intro Γ sc x f S i j v
  unfold Unused
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk v))
  apply TypedPure.both (.mem .top (par A))
  apply TypedPure.neg
  apply TypedPure.ex
  exact .both (.mem .top (.wk (.wk i))) (.reads (.wk (.wk j)) .top (.wk .top))

theorem Unused.sub (h : Unused r A x f S) : Sub r S A :=
  fun y m => ((h y).mp m).1

theorem Unused.move (p : Unused r A x f S) (eq : SameAt r x f g) : Unused r A x g S := by
  intro y
  exact (p y).trans (and_congr Iff.rfl (not_congr
    (exists_congr fun i => and_congr_right fun m => eq i m y)))

theorem Kit.unused (Z : Kit r) (A x f : X) : ∃ S, Unused r A x f S := by
  let P := fun y => ¬ ∃ i, r i x ∧ Reads r f i y
  have p : D1 r P := by
    intro Γ sc y v
    unfold P
    apply TypedPure.neg
    apply TypedPure.ex
    exact .both (.mem .top (par x)) (.reads (par f) .top (.wk v))
  exact Z.cut A p

theorem Picker.rule (p : Picker r A c) (Z : Kit r) (d : X) : Rule r (NextPick r A c d) where
  pure := by
    intro Γ sc x f y i j v
    unfold NextPick
    apply TypedPure.ex
    exact .both (unusedDef (.wk i) (.wk j) .top)
      (.either (.both (pEmpty .top) (.eq (.wk v) (par d)))
        (.both (.neg (pEmpty .top)) (.reads (par c) .top (.wk v))))
  localEq := by
    rintro x f g y w ⟨s,m,n⟩
    exact ⟨s,m.move w,n⟩
  single := by
    rintro x f y z ⟨s,m,n⟩ ⟨t,u,v⟩
    have e : t = s := Z.ext (fun i => (u i).trans (m i).symm)
    subst t
    rcases n with ⟨a,b⟩|⟨a,b⟩ <;> rcases v with ⟨h,j⟩|⟨h,j⟩
    · exact b.trans j.symm
    · exact False.elim (h a)
    · exact False.elim (a h)
    obtain ⟨_,_,_,eq⟩ := p s m.sub a
    exact (eq _ b).trans (eq _ j).symm
  total := by
    intro x f _
    obtain ⟨s,m⟩ := Z.unused A x f
    by_cases h : EmptyAt r s
    · exact ⟨d,s,m,.inl ⟨h,rfl⟩⟩
    obtain ⟨y,e,_,_⟩ := p s m.sub h
    exact ⟨y,s,m,.inr ⟨h,e⟩⟩

theorem NextPick.member (h : NextPick r A c d x f y) (p : Picker r A c) (m : r d A) :
    r y A ∧ ((∃ i, r i x ∧ Reads r f i y) → ∀ z, r z A → ∃ i, r i x ∧ Reads r f i z) := by
  obtain ⟨s,n,⟨l,e⟩|⟨l,e⟩⟩ := h
  · refine ⟨e.symm ▸ m,?_⟩
    intro _ z w
    exact Classical.byContradiction (fun no => l z ((n z).mpr ⟨w,no⟩))
  obtain ⟨v,_,a,b⟩ := p s n.sub l
  have eq := b y e
  subst y
  obtain ⟨u,w⟩ := (n v).mp a
  exact ⟨u,fun h => False.elim (w h)⟩

#print axioms Picker.rule
end LTF.HUGE.Standard.Collapse
