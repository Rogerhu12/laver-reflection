import LTF.TOP3.NameSlots

/-! T3-R. One extra time step suffices to distinguish any two
different names. The new ordinal in block zero detects an infinite
ordinal against any old bag. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}

variable [IsPA M]

theorem Depth.next (h : Depth u u x) : Depth (S u) (S u) x :=
  h.mono (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _))

theorem Depth.ordBound (a : Depth u d (ord i k)) : lt i u ∧ Fits u k := by
  rcases a.view with ⟨j,l,e,b⟩|⟨_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := ord_inj e
    exact b
  · exact (bag_ne_ord e.symm).elim

theorem fresh (u : M) : ¬ Depth u u (ord (num 0) (width u)) :=
  fun e => lt_irrefl _ (fits_iff.mp e.ordBound.2)

theorem newOrdinal (u : M) : Depth (S u) (S u) (ord (num 0) (width u)) :=
  ordFits _ (zero_lt_succ _) (fits_iff.mpr (widthNext _))

def Bounded (u x : M) := ∀ z, mem z x → Depth u u z

theorem Bounded.finite (f : Bounded u (ord i k)) : i = num 0 := by
  rcases zero_le i with p|e
  · exact (fresh u (f _ (H6.Names.comparable.mpr (.inl p)))).elim
  · exact e.symm

theorem oldOrLarge (a : Depth u u x) :
    Bounded u x ∨ ∃ i k, x = ord i k ∧ lt (num 0) i := by
  rcases a.view with ⟨i,k,rfl,g,h⟩|⟨m,s,rfl,l,_,f⟩
  · rcases zero_le i with p|e
    · exact .inr ⟨i,k,rfl,p⟩
    left
    intro z t
    obtain ⟨j,v,rfl,r⟩ := mem_ord.mp t
    rw [← e] at r
    have w : j = num 0 ∧ lt v k := Or.resolve_left r (not_lt_zero _)
    have z : j = i := w.1.trans e
    exact ordFits _ (z.symm ▸ g) (fits_iff.mpr (lt_trans w.2 (fits_iff.mp h)))
  · exact .inl fun z t => (f z (mem_bag.mp t)).mono (le_refl _) (le_of_lt l)

theorem ext (a : Depth u u x) (b : Depth u u y)
    (f : ∀ z, Depth (S u) (S u) z → (mem z x ↔ mem z y)) : x = y := by
  have test := f _ (newOrdinal u)
  rcases oldOrLarge a with p|⟨i,k,rfl,g⟩ <;>
    rcases oldOrLarge b with q|⟨j,l,rfl,h⟩
  · exact H6.Names.extensional a.real b.real fun z =>
      ⟨fun e => (f _ (p z e).next).mp e,fun e => (f _ (q z e).next).mpr e⟩
  · exact (fresh u (p _ (test.mpr (H6.Names.comparable.mpr (.inl h))))).elim
  · exact (fresh u (q _ (test.mp (H6.Names.comparable.mpr (.inl g))))).elim
  · rcases H6.Names.lex i k j l with d|d|d
    · exact d
    · exact (H6.Names.irrefl_ord _ _ ((f _ a.next).mpr d)).elim
    · exact (H6.Names.irrefl_ord _ _ ((f _ b.next).mp d)).elim

#print axioms ext
end LTF.TOP3.Command.Names
