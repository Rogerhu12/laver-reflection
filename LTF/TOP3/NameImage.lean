import LTF.TOP3.NameUnique
import LTF.TOP3.NameBound

/-! T3-R. An image set is determined by both projections of its
finite incidence relation. Fixing block zero prevents a normal bag
from becoming an ordinal after transporting its labels. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

variable [IsPA M]

private theorem packLeft (d : Definable₂ R) (p : Matches (Move R) a b) :
    ∃ c, Valid R c ∧ ∀ x, bit a x → ∃ y, bit b y ∧ mark c x y := by
  let P := fun c x => bit a x → ∃ y, bit b y ∧ mark c x y
  have dp : Definable₂ P := by
    unfold P mark bit pair S
    definable
  have mono : ∀ {c d x}, Covers c d → P c x → P d x := by
    intro c d x k q h
    obtain ⟨y,g,r⟩ := q h
    exact ⟨y,g,k _ _ r⟩
  obtain ⟨c,h,f⟩ := gather (validFamily d) dp mono a (by
    intro x _
    by_cases e : bit a x
    · obtain ⟨y,l,c,r,t⟩ := p.1 _ e
      exact ⟨c,r,fun _ => ⟨y,l,t⟩⟩
    · exact ⟨_,(validFamily d).start,fun g => (e g).elim⟩)
  exact ⟨c,h,fun x t => f x (bit_lt t) t⟩

private theorem packRight (d : Definable₂ R) (p : Matches (Move R) a b) :
    ∃ c, Valid R c ∧ ∀ y, bit b y → ∃ x, bit a x ∧ mark c x y := by
  let P := fun c y => bit b y → ∃ x, bit a x ∧ mark c x y
  have dp : Definable₂ P := by
    unfold P mark bit pair S
    definable
  have mono : ∀ {c d y}, Covers c d → P c y → P d y := by
    intro c d y k q h
    obtain ⟨x,g,r⟩ := q h
    exact ⟨x,g,k _ _ r⟩
  obtain ⟨c,h,f⟩ := gather (validFamily d) dp mono b (by
    intro y _
    by_cases e : bit b y
    · obtain ⟨x,l,c,r,t⟩ := p.2 _ e
      exact ⟨c,r,fun _ => ⟨x,l,t⟩⟩
    · exact ⟨_,(validFamily d).start,fun g => (e g).elim⟩)
  exact ⟨c,h,fun y t => f y (bit_lt t) t⟩

theorem bagMove (d : Definable₂ R) (na : normal a) (nb : normal b)
    (p : Matches (Move R) a b) : Move R (bag a) (bag b) := by
  obtain ⟨c,hc,f⟩ := packLeft d p
  obtain ⟨e,he,g⟩ := packRight d p
  obtain ⟨w,h,l,r⟩ := (validFamily d).merge hc he
  apply withArrow h
  refine .inr ⟨a,b,rfl,rfl,na,nb,?_,?_⟩
  · intro x k
    obtain ⟨y,m,t⟩ := f x k
    exact ⟨y,m,l _ _ t⟩
  · intro y k
    obtain ⟨x,m,t⟩ := g y k
    exact ⟨x,m,r _ _ t⟩

structure Faithful (R : M → M → Prop) : Prop where
  defin : Definable₂ R
  single : Single R
  back : Single (fun j i => R i j)
  base : R (num 0) (num 0)

private theorem keepFinite (f : Faithful R) (p : predOf x (num 0) k) : Move R x x := by
  obtain ⟨i,l,rfl,e⟩ := p
  have z : i = num 0 := (e.resolve_left (not_lt_zero _)).1
  subst i
  exact ordMove f.base l

theorem normalImage (f : Faithful R) (na : normal a) (p : Matches (Move R) a b)
    (tight : ∀ t, lt t b → ¬ (∀ x, bit t x ↔ bit b x)) : normal b := by
  refine ⟨?_,tight⟩
  rintro ⟨i,k,eq⟩
  obtain rfl := H6.Names.bounded_pred (s := b) (i := i) (k := k)
    (fun y h => bit_lt ((eq y).mpr h))
  apply na.1
  refine ⟨num 0,k,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,hy,m⟩ := p.1 x hx
    have py := (eq y).mp hy
    rw [reflection f.defin f.back m (keepFinite f py)]
    exact py
  · intro hx
    exact (p.real f.defin f.single f.back (keepFinite f hx)).mpr ((eq x).mpr hx)

#print axioms bagMove
#print axioms normalImage
end LTF.TOP3.Command.Names
