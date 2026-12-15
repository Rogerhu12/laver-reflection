import LTF.H6.Coherence
import LTF.H6.FreeLogic
import LTF.H6.FreeIntro

/-! Distinct undecided leaves remain independent in the present
completion semantics. The added decisions below are used only to build
a compatible completion; no Mask is claimed for them. -/
namespace LTF.RULES.Leaves
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choice.Choices M} {a d e : M}

theorem noImp (left : Free.Leaf a) (right : Free.Leaf d) (ne : a ≠ d)
    (na : ¬ Free.Negative D W a e) (nd : ¬ Free.Positive D W d e) :
    ¬ Free.Positive D W (atom 3 a d) e := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp na
  obtain ⟨j,hj⟩ := Classical.not_forall.mp nd
  intro yes
  obtain ⟨p,s,m,force⟩ := yes (add i j)
  have noNeg : ¬ mark s a e := fun hit =>
    hi ⟨p,s,Free.weakenBound m (le_add_right i j),Free.byNegative hit⟩
  have noPos : ¬ mark p d e := fun hit =>
    hj ⟨p,s,Free.weakenBound m (le_add_left i j),Free.byPositive hit⟩
  obtain ⟨u,hu⟩ := Diagonal.singleton a e
  obtain ⟨v,hv⟩ := Diagonal.singleton d e
  obtain ⟨r,hr⟩ := Join.combine p u
  obtain ⟨t,ht⟩ := Join.combine s v
  have leaves (c : M) (hit : mark r c e ∨ mark t c e) : Free.Leaf c := by
    rcases hit with hit|hit
    · rcases (hr c e).mp hit with old|added
      · exact m.leaf c e (.inl old)
      · obtain ⟨rfl,_⟩ := (hu c e).mp added
        exact left
    · rcases (ht c e).mp hit with old|added
      · exact m.leaf c e (.inr old)
      · obtain ⟨rfl,_⟩ := (hv c e).mp added
        exact right
  have separate (c : M) (_ : lt c (S (atom 3 a d)))
      (pos : mark r c e) (neg : mark t c e) : False := by
    rcases (hr c e).mp pos with old|added
    · rcases (ht c e).mp neg with no|added
      · exact Free.separate m c e old no
      · obtain ⟨rfl,_⟩ := (hv c e).mp added
        exact noPos old
    · obtain ⟨eq,_⟩ := (hu c e).mp added
      have negAt : mark t a e := eq ▸ neg
      rcases (ht a e).mp negAt with no|added
      · exact noNeg no
      · exact ne ((hv a e).mp added).1
  obtain ⟨w,comp⟩ := Free.completeCut r t (S (atom 3 a d)) e leaves separate
  have includeOld : Free.Includes p s r t :=
    ⟨fun c v h => (hr c v).mpr (.inl h),fun c v h => (ht c v).mpr (.inl h)⟩
  have root := (force w (comp.pull includeOld)).mpr trivial
  have aa := (comp.2 a (lt_trans (Choice.leftSmall 3 a d) (lt_succ_self _))).1
    ((hr a e).mpr (.inr ((hu a e).mpr ⟨rfl,rfl⟩)))
  have dd := (comp.2 d (lt_trans (Choice.rightSmall 3 a d) (lt_succ_self _))).2
    ((ht d e).mpr (.inr ((hv d e).mpr ⟨rfl,rfl⟩)))
  exact dd ((comp.imp (lt_succ_self _)).mp root aa)

/-- For distinct leaves, a forced implication must decide at least
one of its two sides. No totality assumption is used. -/
theorem implicationIff (left : Free.Leaf a) (right : Free.Leaf d) (ne : a ≠ d) :
    Free.Positive D W (atom 3 a d) e ↔
      Free.Negative D W a e ∨ Free.Positive D W d e := by
  constructor
  · intro h
    by_cases old : Free.Negative D W a e
    · exact .inl old
    · exact .inr (Classical.byContradiction fun no => noImp left right ne old no h)
  · exact fun h => h.elim Free.Intro.left Free.Intro.right

#print axioms noImp
#print axioms implicationIff
end LTF.RULES.Leaves
