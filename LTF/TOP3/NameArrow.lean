import LTF.TOP3.NameDepth

/-! T3-R. Transport finite names by an arbitrary relation on the
ordinal blocks. A certificate contains no enumeration of the members
of an infinite ordinal. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}


def Matches (R : M → M → Prop) (a b : M) :=
  (∀ x, bit a x → ∃ y, bit b y ∧ R x y) ∧
  (∀ y, bit b y → ∃ x, bit a x ∧ R x y)

def Arrow (R : M → M → Prop) (c x y : M) :=
  (∃ i j k, x = ord i k ∧ y = ord j k ∧ R i j) ∨
  ∃ a b, x = bag a ∧ y = bag b ∧ normal a ∧ normal b ∧ Matches (mark c) a b

def Valid (R : M → M → Prop) (c : M) := ∀ x y, mark c x y → Arrow R c x y

def Move (R : M → M → Prop) (x y : M) := ∃ c, Valid R c ∧ mark c x y

theorem validDef (dr : Definable₂ R) : Definable (Valid R) := by
  have dn := dpNormal (M := M)
  have db : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable Valid Arrow Matches mark ord bag pair S
  definable

theorem moveDef (dr : Definable₂ R) : Definable₂ (Move R) := by
  have d := validDef dr
  unfold Definable₂ Move mark bit pair S
  definable

theorem Matches.mono (p : Matches R a b) (f : ∀ x y, R x y → U x y) : Matches U a b := by
  constructor
  · intro x q
    obtain ⟨y,r,h⟩ := p.1 _ q
    exact ⟨y,r,f _ _ h⟩
  · intro y q
    obtain ⟨x,r,h⟩ := p.2 _ q
    exact ⟨x,r,f _ _ h⟩

theorem Arrow.mono (p : Arrow R c x y) (f : Covers c d) : Arrow R d x y := by
  rcases p with e|⟨a,b,rfl,rfl,m,n,q⟩
  · exact .inl e
  exact .inr ⟨a,b,rfl,rfl,m,n,q.mono f⟩

theorem Move.view (p : Move R x y) :
    (∃ i j k, x = ord i k ∧ y = ord j k ∧ R i j) ∨
    ∃ a b, x = bag a ∧ y = bag b ∧ normal a ∧ normal b ∧ Matches (Move R) a b := by
  obtain ⟨c,g,e⟩ := p
  rcases g _ _ e with u|⟨a,b,rfl,rfl,m,n,q⟩
  · exact .inl u
  exact .inr ⟨a,b,rfl,rfl,m,n,q.mono fun _ _ h => ⟨c,g,h⟩⟩

variable [IsPA M]

theorem validFamily (dr : Definable₂ R) : Family (Valid R) := by
  refine ⟨validDef dr,fun d x g => (no_mark d x g).elim,?_⟩
  intro c e hc he
  obtain ⟨w,eq⟩ := join c e
  have l : Covers c w := fun x y h => (eq x y).mpr (.inl h)
  have r : Covers e w := fun x y h => (eq x y).mpr (.inr h)
  refine ⟨w,?_,l,r⟩
  intro d x p
  rcases (eq d x).mp p with f|f
  · exact (hc d x f).mono l
  · exact (he d x f).mono r

theorem withArrow (h : Valid R c) (f : Arrow R c x y) : Move R x y := by
  obtain ⟨w,t⟩ := insertMark c x y
  have g : Covers c w := fun a b e => (t a b).mpr (.inl e)
  refine ⟨w,?_,(t x y).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro a b p
  rcases (t a b).mp p with r|⟨rfl,rfl⟩
  · exact (h a b r).mono g
  · exact f.mono g

theorem ordMove (r : R i j) (k : M) : Move R (ord i k) (ord j k) :=
  withArrow (c := num 0) (fun x y h => (no_mark x y h).elim)
    (.inl ⟨i,j,k,rfl,rfl,r⟩)

theorem Move.atOrd (p : Move R (ord i k) y) : ∃ j, y = ord j k ∧ R i j := by
  rcases p.view with ⟨a,b,c,e,f,h⟩|⟨_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := ord_inj e
    exact ⟨b,f,h⟩
  · exact (bag_ne_ord e.symm).elim

theorem Move.atBag (p : Move R (bag a) y) :
    ∃ b, y = bag b ∧ normal a ∧ normal b ∧ Matches (Move R) a b := by
  rcases p.view with ⟨_,_,_,e,_⟩|⟨c,b,e,f,h⟩
  · exact (bag_ne_ord e).elim
  · obtain rfl := bag_inj e
    exact ⟨b,f,h⟩

#print axioms Move.view
#print axioms validFamily
end LTF.TOP3.Command.Names
