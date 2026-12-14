import LTF.H6.SubstLogic

/-! Syntax-only constructors for the existing paired traversal certificate. -/
namespace LTF.RULES.PairedBuild
open LTF.A.Model LTF.H6
open LTF.H6.Norm (Paired Under)
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {x y a b c d t s : M}

def Law (t x y c d : M) := c = d ∨ Replacement.step t x y c d ∨ Under t x y c d
def Closed (t x y : M) := ∀ c d, mark t c d → Law t x y c d

theorem Law.mono (h : Law t x y c d) (keep : ∀ a b, mark t a b → mark s a b) :
    Law s x y c d := by
  rcases h with eq | step | under
  · exact .inl eq
  · rcases step with ⟨i,j,k,l,atoms | neg | imp⟩
    · exact .inr (.inl ⟨i,j,k,l,.inl atoms⟩)
    · obtain ⟨e,f,h⟩ := neg
      exact .inr (.inl ⟨i,j,k,l,.inr (.inl ⟨e,f,keep i k h⟩)⟩)
    · obtain ⟨e,f,h,g⟩ := imp
      exact .inr (.inl ⟨i,j,k,l,.inr (.inr ⟨e,f,keep i k h,keep j l g⟩)⟩)
  · obtain ⟨i,j,k,e,f,xi,yi,h⟩ := under
    exact .inr (.inr ⟨i,j,k,e,f,xi,yi,keep j k h⟩)

theorem merge (h : Closed t x y) (g : Closed s x y) :
    ∃ u, Closed u x y ∧
      (∀ a b, mark t a b → mark u a b) ∧ (∀ a b, mark s a b → mark u a b) := by
  obtain ⟨u,hu⟩ := Join.combine t s
  have left (a b : M) (k : mark t a b) : mark u a b := (hu a b).mpr (.inl k)
  have right (a b : M) (k : mark s a b) : mark u a b := (hu a b).mpr (.inr k)
  refine ⟨u,?_,left,right⟩
  intro a b k
  exact ((hu a b).mp k).elim (fun z => (h a b z).mono left)
    (fun z => (g a b z).mono right)

theorem record (h : Closed t x y) (root : Law t x y a d) : Paired x y a d := by
  obtain ⟨s,hs⟩ := Diagonal.singleton a d
  obtain ⟨u,hu⟩ := Join.combine t s
  have keep (c q : M) (k : mark t c q) : mark u c q := (hu c q).mpr (.inl k)
  refine ⟨u,(hu a d).mpr (.inr ((hs a d).mpr ⟨rfl,rfl⟩)),?_⟩
  intro c q k
  rcases (hu c q).mp k with old | new
  · exact (h c q old).mono keep
  · obtain ⟨rfl,rfl⟩ := (hs c q).mp new
    exact root.mono keep

theorem empty (x y : M) : Closed (num 0) x y :=
  fun _ _ h => (not_lt_zero _ (Names.bit_lt h)).elim

theorem same (x y a : M) : Paired x y a a :=
  record (empty x y) (.inl rfl)

theorem equality {i j k l : M}
    (r : Replacement.changeIndex x y i k) (s : Replacement.changeIndex x y j l) :
    Paired x y (atom 0 i j) (atom 0 k l) :=
  record (empty x y) (.inr (.inl ⟨i,j,k,l,.inl ⟨r,s,.inl ⟨rfl,rfl⟩⟩⟩))

theorem membership {i j k l : M}
    (r : Replacement.changeIndex x y i k) (s : Replacement.changeIndex x y j l) :
    Paired x y (atom 1 i j) (atom 1 k l) :=
  record (empty x y) (.inr (.inl ⟨i,j,k,l,.inl ⟨r,s,.inr ⟨rfl,rfl⟩⟩⟩))

theorem negate (h : Paired x y a d) :
    Paired x y (Choice.negCode a) (Choice.negCode d) := by
  obtain ⟨t,root,closed⟩ := h
  exact record closed (.inr (.inl ⟨a,a,d,d,.inr (.inl ⟨rfl,rfl,root⟩)⟩))

theorem implication (h : Paired x y a c) (g : Paired x y b d) :
    Paired x y (atom 3 a b) (atom 3 c d) := by
  obtain ⟨t,ht,ct⟩ := h
  obtain ⟨s,hs,cs⟩ := g
  obtain ⟨u,closed,left,right⟩ := merge ct cs
  exact record closed (.inr (.inl ⟨a,b,c,d,.inr (.inr
    ⟨rfl,rfl,left a c ht,right b d hs⟩)⟩))

#print axioms same
#print axioms equality
#print axioms negate
#print axioms implication
end LTF.RULES.PairedBuild
