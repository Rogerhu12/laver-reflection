import LTF.H6.Assignment

/-! Stable witness choices. A free relation W(i,c,e,x) certifies the labels
permitted for a negative universal at body c in environment e. A positive
universal must answer *all* such labels in the domain as well as the whole
current challenge. No bound or uniqueness of W is needed for agreement. -/
namespace LTF.H6.Choice
open LTF.A.Model
open Diagonal (Lookup atom)
open Assignment (Admissible Change)
variable {M : Type} [Ops M]

abbrev Choices (M : Type) := M → M → M → M → Prop

def negCode (x : M) := pair (num 2) (pair x (num 0))

inductive Constructor : M → Prop where
  | eq (i j : M) : Constructor (atom 0 i j)
  | mem (i j : M) : Constructor (atom 1 i j)
  | neg (x : M) : Constructor (negCode x)
  | imp (x y : M) : Constructor (atom 3 x y)
  | all (i y : M) : Constructor (atom 4 i y)

/-- Use the same least code in both universal clauses. -/
def Next (e i x v : M) : Prop :=
  Change e i x v ∧ ∀ u, lt u v → ¬ Change e i x u

def Atoms (s c e : M) : Prop :=
  ∀ i j x y, Lookup e i x → Lookup e j y →
    (c = atom 0 i j → (mark s c e ↔ x = y)) ∧
    (c = atom 1 i j → (mark s c e ↔ Names.mem x y))

def Connectives (p s c e : M) : Prop :=
  ∀ x, (c = negCode x → mark p x e ∧ (mark s c e ↔ ¬ mark s x e)) ∧
    (∀ y, c = atom 3 x y →
      mark p x e ∧ mark p y e ∧ (mark s c e ↔ (mark s x e → mark s y e)))

def Binders (D : M → Prop) (W : Choices M) (b p s c e : M) : Prop :=
  ∀ i y, c = atom 4 i y →
    (mark s c e → ∀ x, (lt x b ∨ W i y e x) → D x →
      ∃ v, Next e i x v ∧ mark p y v ∧ mark s y v) ∧
    (¬ mark s c e → ∃ x, D x ∧ W i y e x ∧
      ∃ v, Next e i x v ∧ mark p y v ∧ ¬ mark s y v)

def Mask (D : M → Prop) (W : Choices M) (b p s : M) : Prop :=
  ∀ c e, mark p c e → Constructor c ∧ Atoms s c e ∧
    Connectives p s c e ∧ Binders D W b p s c e

def Positive (D : M → Prop) (W : Choices M) (c e : M) : Prop :=
  ∀ b, ∃ p s, mark p c e ∧ mark s c e ∧ Mask D W b p s

def Valid (D : M → Prop) (W : Choices M) (c : M) : Prop :=
  ∀ e, Admissible D e → Positive D W c e

variable [IsPA M]

theorem nextUnique {e i x u v : M} (a : Next e i x u) (b : Next e i x v) : u = v := by
  rcases lt_trichotomy u v with l | e | l
  · exact (b.2 _ l a.1).elim
  · exact e
  · exact (a.2 _ l b.1).elim

/-- Least assignment codes are available internally. This choice
constrains only the code for a given update, never the new label. -/
theorem nextExists (e i x : M) : ∃ v, Next e i x v := by
  obtain ⟨v,hv⟩ := Assignment.replaceName i x e
  have d : Definable (fun v => ¬ Change e i x v) := by
    unfold Definable Change
    apply dp_not
    apply dp_and
    · apply Assignment.dpLookup <;> definable
    · apply dp_all
      apply dp_imp
      · apply dp_not
        apply dp_eq <;> definable
      · apply dp_all
        apply dp_imp <;> apply Assignment.dpLookup <;> definable
  apply Classical.byContradiction
  intro no
  apply (strong_induction_on v d _ : ¬ Change e i x v) hv
  exact fun u ih h => no ⟨u,h,ih⟩

theorem leftSmall (k : Nat) (x y : M) : lt x (atom k x y) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

theorem rightSmall (k : Nat) (x y : M) : lt y (atom k x y) :=
  lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))

theorem negSmall (x : M) : lt x (negCode x) :=
  lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)

variable {D : M → Prop} {W : Choices M} {b k p s t u a c e : M}

private theorem agreeBinder {i y : M}
    (f : Binders D W b p s (atom 4 i y) e)
    (g : Binders D W k t u (atom 4 i y) e)
    (ih : ∀ v, mark p y v → mark t y v → (mark s y v ↔ mark u y v)) :
    mark s (atom 4 i y) e → mark u (atom 4 i y) e := by
  intro yes
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,dx,hx,v,hv,cv,nv⟩ := (g i y rfl).2 bad
  obtain ⟨w,hw,cw,pw⟩ := (f i y rfl).1 yes x (.inr hx) dx
  obtain rfl := nextUnique hw hv
  exact nv ((ih _ cw cv).mp pw)

/-- A pair of diagrams may use unrelated challenge bounds. The
induction predicate only mentions the four masks. It does not need
definability of the domain or of the choice relation. -/
theorem agree (f : Mask D W b p s) (g : Mask D W k t u) (c : M) :
    ∀ e, mark p c e → mark t c e → (mark s c e ↔ mark u c e) := by
  let P := fun z => ∀ v, mark p z v → mark t z v → (mark s z v ↔ mark u z v)
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · apply dp_mark <;> definable
    apply dp_imp
    · apply dp_mark <;> definable
    apply dp_iff <;> apply dp_mark <;> definable
  apply strong_induction_on c dp
  intro z ih v hv kv
  obtain ⟨ctor,fa,fc,fb⟩ := f z v hv
  obtain ⟨_,ga,gc,gb⟩ := g z v kv
  cases ctor with
  | eq i j =>
    obtain ⟨x,hx⟩ := Diagonal.existsLookup v i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup v j
    exact ((fa i j x y hx hy).1 rfl).trans ((ga i j x y hx hy).1 rfl).symm
  | mem i j =>
    obtain ⟨x,hx⟩ := Diagonal.existsLookup v i
    obtain ⟨y,hy⟩ := Diagonal.existsLookup v j
    exact ((fa i j x y hx hy).2 rfl).trans ((ga i j x y hx hy).2 rfl).symm
  | neg x =>
    obtain ⟨h₁,k₁⟩ := (fc x).1 rfl
    obtain ⟨h₂,k₂⟩ := (gc x).1 rfl
    exact k₁.trans ((not_congr (ih x (negSmall x) v h₁ h₂)).trans k₂.symm)
  | imp x y =>
    obtain ⟨a₁,b₁,k₁⟩ := (fc x).2 y rfl
    obtain ⟨a₂,b₂,k₂⟩ := (gc x).2 y rfl
    have hx := ih x (leftSmall 3 x y) v a₁ a₂
    have hy := ih y (rightSmall 3 x y) v b₁ b₂
    exact k₁.trans ((imp_congr hx hy).trans k₂.symm)
  | all i y =>
    have iy := ih y (rightSmall 4 i y)
    exact ⟨agreeBinder fb gb iy,agreeBinder gb fb
      (fun w v' h' => (iy w h' v').symm)⟩

theorem mpAt (h : Positive D W a e) (k : Positive D W (atom 3 a c) e) :
    Positive D W c e := by
  intro b
  obtain ⟨p,s,hp,hs,f⟩ := h (num 0)
  obtain ⟨t,u,ht,hu,g⟩ := k b
  obtain ⟨ta,tc,imp⟩ := ((g _ _ ht).2.2.1 a).2 c rfl
  exact ⟨t,u,tc,imp.mp hu ((agree f g a e hp ta).mp hs),g⟩

theorem mp (h : Valid D W a) (k : Valid D W (atom 3 a c)) : Valid D W c :=
  fun e he => mpAt (h e he) (k e he)

#print axioms nextExists
#print axioms agree
#print axioms mp
end LTF.H6.Choice
