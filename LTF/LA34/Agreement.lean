import LTF.LA34.Diagram

/-! Agreement uses internal codes throughout. A formation table need
only contain the root and identify a legal constructor with its children
at every entry. No signs, assignments or proof lines occur in it. -/
namespace LTF.LA34
open LTF.A.Model

variable {M : Type} [Ops M]

inductive Node (P : M → Prop) : M → Prop where
  | eq (i j : M) : Node P (binaryCode 0 i j)
  | mem (i j : M) : Node P (binaryCode 1 i j)
  | neg (x : M) : P x → Node P (negCode x)
  | imp (x y : M) : P x → P y → Node P (binaryCode 3 x y)
  | all (i y : M) : P y → Node P (binaryCode 4 i y)

def Formed (c : M) : Prop :=
  ∃ w, bit w c ∧ ∀ z, bit w z → Node (bit w) z

def Agree (p s t u c : M) : Prop :=
  ∀ e v, mark p c e → mark t c v → (mark s c e ↔ mark u c v)

variable [IsPA M]

theorem leftSmall (k : Nat) (x y : M) : lt x (binaryCode k x y) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

theorem rightSmall (k : Nat) (x y : M) : lt y (binaryCode k x y) :=
  lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))

theorem negSmall (x : M) : lt x (negCode x) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

private theorem agreeAt {D : M → Prop} {b p s t u w : M}
    (one : D (num 1)) (big : lt (num 1) b)
    (f : Diagram D b p s) (g : Diagram D b t u)
    (tree : ∀ z, bit w z → Node (bit w) z) (c : M) :
    bit w c → Agree p s t u c := by
  have hdef : Definable (fun z => bit w z → Agree p s t u z) := by
    have db : Definable (bit w) := by unfold bit pair S; definable
    unfold Definable Agree
    repeat' first
      | apply dp_mark
      | apply app₁ db
      | apply dt_var
      | apply dt_const
      | apply dp_iff
      | apply dp_imp
      | apply dp_all
  apply strong_induction_on c hdef
  intro z ih hz
  cases tree z hz with
  | eq i j =>
    intro e v he hv
    exact iff_of_false (((f _ _ he).1 i j).1 rfl) (((g _ _ hv).1 i j).1 rfl)
  | mem i j =>
    intro e v he hv
    exact iff_of_false (((f _ _ he).1 i j).2 rfl) (((g _ _ hv).1 i j).2 rfl)
  | neg x hx =>
    intro e v he hv
    obtain ⟨a,fa⟩ := ((f _ _ he).2.1 x).1 rfl
    obtain ⟨d,gd⟩ := ((g _ _ hv).2.1 x).1 rfl
    exact fa.trans ((not_congr (ih x (negSmall x) hx e v a d)).trans gd.symm)
  | imp x y hx hy =>
    intro e v he hv
    obtain ⟨a,d,fa⟩ := ((f _ _ he).2.1 x).2 y rfl
    obtain ⟨a',d',ga⟩ := ((g _ _ hv).2.1 x).2 y rfl
    have h₁ := ih x (leftSmall 3 x y) hx e v a a'
    have h₂ := ih y (rightSmall 3 x y) hy e v d d'
    exact fa.trans ((imp_congr h₁ h₂).trans ga.symm)
  | all i y hy =>
    intro e v he hv
    have a := (f _ _ he).2.2 i y rfl
    have d := (g _ _ hv).2.2 i y rfl
    have same := ih y (rightSmall 4 i y) hy
    constructor
    · intro yes
      apply Classical.byContradiction
      intro no
      obtain ⟨_,_,v',_,hv',bad⟩ := d.2 no
      obtain ⟨e',_,he',good⟩ := a.1 yes (num 1) big one
      exact bad ((same e' v' he' hv').mp good)
    · intro yes
      apply Classical.byContradiction
      intro no
      obtain ⟨_,_,e',_,he',bad⟩ := a.2 no
      obtain ⟨v',_,hv',good⟩ := d.1 yes (num 1) big one
      exact bad ((same e' v' he' hv').mpr good)

theorem agree {D : M → Prop} {b p s t u c : M}
    (one : D (num 1)) (big : lt (num 1) b)
    (f : Diagram D b p s) (g : Diagram D b t u)
    (hc : Formed c) : Agree p s t u c := by
  obtain ⟨w,hw,tree⟩ := hc
  exact agreeAt one big f g tree c hw

theorem larger (b : M) : ∃ k, lt b k ∧ lt (num 1) k := by
  refine ⟨S (add b (num 1)),lt_succ.mpr (le_add_right _ _),?_⟩
  rw [add_comm]
  exact lt_succ.mpr (le_add_right _ _)

theorem restrict {D : M → Prop} {b k p s : M}
    (d : Diagram D k p s) (small : lt b k) : Diagram D b p s := by
  intro c v h
  obtain ⟨a,l,r⟩ := d c v h
  refine ⟨a,l,?_⟩
  intro i y e
  have u := r i y e
  exact ⟨fun pos x hx => u.1 pos x (lt_trans hx small),u.2⟩

/-- Use a common challenge above the default label. Agreement is only
needed at the shared antecedent. Keep the implication's two masks,
including every negative binder witness, at the requested challenge. -/
theorem applyAt {D : M → Prop} {a c : M} (one : D (num 1)) (wf : Formed a)
    (ant : ValidAt D a) (arr : ValidAt D (binaryCode 3 a c)) : ValidAt D c := by
  intro e assignment b
  obtain ⟨k,hb,big⟩ := larger b
  obtain ⟨p,s,hp,hs,f⟩ := ant e assignment k
  obtain ⟨t,u,ht,hu,g⟩ := arr e assignment k
  obtain ⟨ta,tc,eq⟩ := ((g _ _ ht).2.1 a).2 c rfl
  have ua := (agree one big f g wf e e hp ta).mp hs
  exact ⟨t,u,tc,eq.mp hu ua,restrict g hb⟩

#print axioms agree
#print axioms applyAt
end LTF.LA34
