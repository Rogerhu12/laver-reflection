import LTF.TOP3.NameExt

/-! T3-R. Construct the actual pair in the enlarged depth bound.
The full pairing equation holds for all names and remains true at
every legal image, including off-image test arguments. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

open LTF.E.Coded.PAQuery (Table)
variable [IsPA M] {T : Table s t}

def Pairing (x y z : M) := ∀ w, mem w z ↔ w = x ∨ w = y

theorem Pairing.bounded (p : Pairing x y z) (a : Depth u u x) (b : Depth u u y) :
    Bounded u z := by
  intro w h
  rcases (p w).mp h with rfl|rfl
  · exact a
  · exact b

theorem pairing (a : Depth u u x) (b : Depth u u y) :
    ∃ z, Depth (S u) (S u) z ∧ Pairing x y z := by
  obtain ⟨z,g,f⟩ := H6.Names.codedDouble a.real b.real
  have p : Pairing x y z := H6.Names.unpackDouble f
  have r := p.bounded a b
  refine ⟨z,?_,p⟩
  rcases H6.Names.inspect g with ⟨i,k,rfl,_⟩|⟨j,rfl,_⟩|⟨s,rfl,n,_⟩|⟨j,rfl,_⟩
  · obtain rfl := r.finite
    have l : le k (width u) := by
      apply le_of_not_lt
      intro t
      exact fresh u (r _ (H6.Names.comparable.mpr (.inr ⟨rfl,t⟩)))
    exact ordFits _ (zero_lt_succ _) (fits_iff.mpr (lt_of_le_of_lt l (widthNext _)))
  · rcases f with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact (H6.Names.bound_ne_ord e).elim
    · exact (H6.Names.bound_ne_bag e).elim
  · exact bagDepth (lt_succ_self u) n fun z t =>
      (r z (mem_bag.mpr t)).mono (le_of_lt (lt_succ_self u)) (le_refl _)
  · rcases f with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact (H6.Names.graph_ne_ord e).elim
    · exact (H6.Names.graph_ne_bag e).elim

theorem Bounded.inverse (b : Bounded u x) (f : Faithful R)
    (e : Move R x y) (h : mem z y) : ∃ w, mem w x ∧ Move R w z := by
  rcases e.view with ⟨i,j,k,rfl,rfl,d⟩|⟨r,t,rfl,rfl,_,_,p⟩
  · obtain rfl := b.finite
    have g : j = num 0 := f.single _ _ _ d f.base
    subst j
    refine ⟨z,h,?_⟩
    obtain ⟨m,n,rfl,t⟩ := mem_ord.mp h
    have q : m = num 0 := (Or.resolve_left t (not_lt_zero _)).1
    subst m
    exact ordMove f.base n
  obtain ⟨w,q,t⟩ := p.2 z (mem_bag.mp h)
  exact ⟨w,mem_bag.mpr q,t⟩

theorem Pairing.moves (g : Pairing x y z) (l : lt (num 0) h)
    (a : Ok s u x) (b : Ok s u y) (c : Ok s u z) (r : Row T h j)
    (m : lt (T.action j u) s) :
    Pairing (push s t j x) (push s t j y) (push s t j z) := by
  intro w
  constructor
  · intro p
    have f := faithful l (lt_of_le_of_lt (zero_le _) c.1) r
    obtain ⟨v,d,e⟩ := (g.bounded a.2 b.2).inverse f (action l c r m).1 p
    rcases (g v).mp d with rfl|rfl
    · exact .inl (push_eq e).symm
    · exact .inr (push_eq e).symm
  rintro (rfl|rfl)
  · exact (respects l a c r m).2.mp ((g _).mpr (.inl rfl))
  · exact (respects l b c r m).2.mp ((g _).mpr (.inr rfl))

#print axioms pairing
#print axioms Pairing.moves
end LTF.TOP3.Command.Names
