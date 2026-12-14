import LTF.TOP3.NoStart
import LTF.H6.FreeIntro

/-! T3-R. The positive diagram in a block state may start at any
admissible assignment. A label placed beyond the formula code survives
all its binder updates. Its size remains available to the actual H6
selector at every child, including nonstandard children. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup atom)
open LTF.H6.Choice (chart Next negCode)
open LTF.H6.Tower (names selector)
open LTF.H6.Assignment (Admissible)
variable {M : Type} [Ops M] [IsPA M] {e v i j x y p q b c : M}

abbrev D (x : M) := Names.domain x (num 0)
abbrev Pos (p e : M) := Free.Positive (names (num 0)) (chart selector) p e
abbrev Neg (p e : M) := Free.Negative (names (num 0)) (chart selector) p e

def Room (e p b : M) :=
  Admissible (names (num 0)) e ∧
    ∃ j x, lt p j ∧ Lookup e j x ∧ lt (num 1) x ∧ lt b x

theorem init (p b : M) : ∃ e, Room e p b := by
  let y := Names.ord (num 0) (add b (num 1))
  have h : Admissible (names (num 0)) (num 0 : M) :=
    Assignment.admissibleNil (Assignment.defaultDomain (num 0 : M))
  obtain ⟨e,he,ae⟩ := Assignment.changeIn h (Names.finite_dom (add b (num 1)) (num 0)) (S p)
  refine ⟨e,ae,S p,y,lt_succ_self _,he.1,?_,?_⟩
  · exact lt_of_le_of_lt (le_add_left _ _) (snd_lt_pair _ _)
  · exact lt_of_le_of_lt (le_add_right _ _) (snd_lt_pair _ _)

theorem Room.shrink (r : Room e p b) (sub : le q p) (less : le c b) :
    Room e q c := by
  obtain ⟨a,j,w,h,rd,l,t⟩ := r
  exact ⟨a,j,w,lt_of_le_of_lt sub h,rd,l,lt_of_le_of_lt less t⟩

theorem Room.down (r : Room e p b) (sub : lt q p) : Room e q b :=
  r.shrink (le_of_lt sub) (le_refl _)

theorem Room.move (r : Room e p b) (slot : lt i p) (sub : lt q p)
    (dx : D x) (k : Next e i x v) : Room v q b := by
  obtain ⟨a,j,w,h,rd,l,t⟩ := r
  have ne : j ≠ i := by
    intro e
    subst j
    exact lt_asymm h slot
  exact ⟨Assignment.preserves a dx k.1,j,w,lt_trans sub h,k.1.2 j ne w rd,l,t⟩

theorem Room.child (r : Room e (atom 4 i p) b) (dx : D x) (k : Next e i x v) :
    Room v p b :=
  r.move (Choice.leftSmall ..) (Choice.rightSmall ..) dx k

theorem Room.size (r : Room e p b) : lt b e ∧ lt (num 1) e := by
  obtain ⟨_,j,w,_,rd,l,t⟩ := r
  have g : Gets e j w := by
    apply Classical.byContradiction
    intro h
    rw [(rd h).2] at l
    exact lt_irrefl _ l
  obtain ⟨z,_,h⟩ := g
  have we := lt_of_lt_of_le (fst_lt_pair w z) (lt_succ.mp h.2.1)
  exact ⟨lt_trans t we,lt_trans l we⟩

theorem Room.read (r : Room e p b) (g : Lookup e i x) : lt x e := by
  by_cases h : Gets e i x
  · obtain ⟨z,_,d⟩ := h
    exact lt_of_lt_of_le (fst_lt_pair x z) (lt_succ.mp d.2.1)
  · rw [(g h).2]
    exact r.size.2

theorem permits (dx : D x) (h : le x e) (i p : M) : chart selector i p e x := by
  apply (Tower.eligible ..).mpr
  refine ⟨?_,fun _ _ => Names.mono dx (zero_le _)⟩
  exact lt_of_le_of_lt (le_trans h (le_add_right e p))
    (lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) (Tower.lt_lim _)))

theorem Room.allow (r : Room e p b) (dx : D x) (h : le x b) (i y : M) :
    chart selector i y e x :=
  permits dx (le_trans h (le_of_lt r.size.1)) i y

theorem Room.witness (r : Room e (Binders.existsAt i p) b)
    (dx : D x) (h : le x b)
    (f : ∀ v, Next e i x v → Room v p b → Pos p v) :
    Pos (Binders.existsAt i p) e := by
  obtain ⟨v,m⟩ := Choice.nextExists e i x
  have rr : Room e (atom 4 i (negCode p)) b := r.down (Choice.negSmall _)
  have child := rr.child dx m
  exact Free.Intro.witness (a := p) dx (r.allow dx h i (negCode p)) m (f v m (child.down (Choice.negSmall _)))

theorem Room.all (r : Room e (atom 4 i p) b)
    (f : ∀ x, D x → ∀ v, Next e i x v → Room v p b → Pos p v) :
    Pos (atom 4 i p) e :=
  Free.genAt i fun x dx v m => f x dx v m (r.child dx m)

theorem Room.counter (r : Room e (atom 4 i p) b)
    (dx : D x) (h : le x b)
    (f : ∀ v, Next e i x v → Room v p b → Neg p v) :
    Neg (atom 4 i p) e := by
  obtain ⟨v,m⟩ := Choice.nextExists e i x
  exact Free.negativeAll dx (r.allow dx h i p) m (f v m (r.child dx m))

theorem Room.noWitness (r : Room e (Binders.existsAt i p) b)
    (f : ∀ x, D x → ∀ v, Next e i x v → Room v p b → Neg p v) :
    Neg (Binders.existsAt i p) e := by
  have rr : Room e (atom 4 i (negCode p)) b := r.down (Choice.negSmall _)
  exact Free.Intro.deny (rr.all fun x dx v m rc =>
    Free.Intro.negate (f x dx v m (rc.down (Choice.negSmall _))))

#print axioms Room.witness
#print axioms Room.all
end LTF.TOP3.Signs
