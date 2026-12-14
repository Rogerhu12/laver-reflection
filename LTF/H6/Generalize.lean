import LTF.H6.Tower
import LTF.H6.Join
import LTF.H6.Atoms
import LTF.A.HoldsCollection

/-! Generalization for the same selector and the same interpretation
as adjacent descent. The induction parameter is an index of a label
in a model of PA. Combining all challenges uses an actual coded
union and agreement on overlapping visits. -/
namespace LTF.H6.Tower
open Laver.Arith
open LTF.A.Model
open Choice
open Diagonal (atom)
open Names.Code (domF sat_dom alt sat_alt)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

/-- Slots k,i,y,e,h,b before binding the two masks. -/
def batchF (w : Form 4) : Form 6 :=
  .ex (.ex (.and (maskF w (.var 6) (.var 7) (.var 1) (.var 0))
    (.all (.imp (.lt (.var 0) (.var 3))
      (.imp (alt (.lt (.var 0) (.var 8))
        (chooseF w (.var 4) (.var 5) (.var 6) (.var 0)))
      (.imp (domF (.var 0) (.var 7))
        (witnessF (.var 2) (.var 1) (.var 6) (.var 4) (.var 5) (.var 0) true)))))))

def Responses (w : Form 4) (h b i y e p s x : M) :=
  (lt x b ∨ chart w i y e x) → Names.domain x h →
    ∃ v, Next e i x v ∧ mark p y v ∧ mark s y v

def Batch (w : Form 4) (h b i y e k : M) :=
  ∃ p s, Mask (names h) (chart w) b p s ∧
    ∀ x, lt x k → Responses w h b i y e p s x

theorem batchAt (w : Form 4) (h b i y e k : M) :
    sat (ext k (ext i (ext y (ext e (ext h (ext b Fin.elim0)))))) (batchF w) ↔
      Batch w h b i y e k := by
  simp only [batchF,witnessF,sat,sat_ex,sat_and,sat_alt,sat_choose,sat_dom,
    sat_bitF,sat_next,sat_mask,val_lift]
  <;> rfl

theorem batchDef (w : Form 4) (h b i y e : M) :
    Definable (Batch w h b i y e) := by
  let σ := ext i (ext y (ext e (ext h (ext b Fin.elim0))))
  have z : Batch w h b i y e = (fun k => sat (ext k σ) (batchF w)) :=
    funext fun k => propext (batchAt w h b i y e k).symm
  rw [z]
  apply Cutoff.dp_sat (batchF w) (fun a : Fin 1 → M => ext (a 0) σ)
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact dt_var 0
  · exact dt_const (σ l)

variable {w : Form 4} {h b i y e : M}

theorem collectAt {k : M}
    (good : ∀ x, Names.domain x h → ∀ v, Next e i x v →
      Choice.Positive (names h) (chart w) y v) : Batch w h b i y e k := by
  apply induction_on k (batchDef w h b i y e)
  · refine ⟨num 0,num 0,?_,fun x hx => (not_lt_zero _ hx).elim⟩
    intro c v hp
    exact (not_lt_zero _ (Names.bit_lt hp)).elim
  · intro x prev
    obtain ⟨p,s,a,steps⟩ := prev
    by_cases needed : (lt x b ∨ chart w i y e x) ∧ Names.domain x h
    · obtain ⟨v,d⟩ := nextExists e i x
      obtain ⟨t,u,hit,yes,z⟩ := good x needed.2 v d b
      obtain ⟨l,r,lr,left,right⟩ := Join.merge a z
      refine ⟨l,r,lr,?_⟩
      intro j hj can adm
      rcases lt_succ.mp hj with lt | eq
      · obtain ⟨v',d',hit',yes'⟩ := steps j lt can adm
        have g := left y v' hit'
        exact ⟨v',d',g.1,g.2.mp yes'⟩
      · subst j
        have g := right y v hit
        exact ⟨v,d,g.1,g.2.mp yes⟩
    · refine ⟨p,s,a,?_⟩
      intro j hj can adm
      rcases lt_succ.mp hj with lt | eq
      · exact steps j lt can adm
      · subst j
        exact (needed ⟨can,adm⟩).elim

theorem collect {k : M} (he : Assignment.Admissible (names h) e)
    (good : Choice.Valid (names h) (chart w) y) : Batch w h b i y e k :=
  collectAt (fun _ dx v d =>
    good v (Assignment.preserves (D := names h) he dx d.1))

private theorem addBinder {p s : M} (a : Mask (names h) (chart w) b p s)
    (all : ∀ x, Responses w h b i y e p s x) :
    ∃ t u, mark t (atom 4 i y) e ∧ mark u (atom 4 i y) e ∧
      Mask (names h) (chart w) b t u := by
  apply Join.append a
  · intro old
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx,sel,v,d,_,bad⟩ := ((a _ _ old).2.2.2 i y rfl).2 no
    obtain ⟨v',d',_,yes⟩ := all x (.inr sel) hx
    obtain rfl := nextUnique d d'
    exact bad yes
  · intro t u ext pos
    refine ⟨.all i y,?_,?_,?_⟩
    · intro j k x z _ _
      constructor
      · intro g
        have absurd : 4 = 0 := num_inj.mp (pair_inj g).1
        omega
      · intro g
        have absurd : 4 = 1 := num_inj.mp (pair_inj g).1
        omega
    · intro x
      constructor
      · intro g
        have absurd : 4 = 2 := num_inj.mp (pair_inj g).1
        omega
      · intro z g
        have absurd : 4 = 3 := num_inj.mp (pair_inj g).1
        omega
    · intro j z eq
      have names := pair_inj (pair_inj eq).2
      obtain rfl := names.1
      obtain rfl := (pair_inj names.2).1
      refine ⟨?_,fun bad => (bad pos).elim⟩
      intro _ x ask dx
      obtain ⟨v,d,hv,pv⟩ := all x ask dx
      have k := ext _ _ hv
      exact ⟨v,d,k.1,k.2.mp pv⟩

/-- The hypothesis is local to the updates of e. This is useful
inside alternating quantifiers where y need not be valid at unrelated
valuations. -/
theorem genAtWith (i : M)
    (small : ∃ k, ∀ x, chart w i y e x → lt x k)
    (good : ∀ x, Names.domain x h → ∀ v, Next e i x v →
      Choice.Positive (names h) (chart w) y v) :
    Choice.Positive (names h) (chart w) (atom 4 i y) e := by
  intro b
  obtain ⟨k,bound⟩ := small
  obtain ⟨p,s,a,steps⟩ :=
    collectAt (b := b) (i := i) (k := add b k) good
  apply addBinder a
  intro x can adm
  have lt : lt x (add b k) :=
    can.elim (fun t => lt_of_lt_of_le t (le_add_right _ _))
      (fun t => lt_of_lt_of_le (bound x t) (le_add_left _ _))
  exact steps x lt can adm

theorem genAt (i : M)
    (good : ∀ x, Names.domain x h → ∀ v, Next e i x v →
      Choice.Positive (names h) (chart selector) y v) :
    Choice.Positive (names h) (chart selector) (atom 4 i y) e :=
  genAtWith i ⟨lim (S (S (add e y))),fun x d => ((eligible i y e x).mp d).1⟩ good

theorem genWith
    (small : ∀ e, ∃ k, ∀ x, chart w i y e x → lt x k)
    (good : Choice.Valid (names h) (chart w) y) :
    Choice.Valid (names h) (chart w) (atom 4 i y) := by
  intro e he
  exact genAtWith i (small e) (fun _ dx v d =>
    good v (Assignment.preserves (D := names h) he dx d.1))

theorem gen (i : M) (good : Choice.Valid (names h) (chart selector) y) :
    Choice.Valid (names h) (chart selector) (atom 4 i y) :=
  genWith (fun e => ⟨lim (S (S (add e y))),fun x d => ((eligible i y e x).mp d).1⟩) good

theorem genPA (h i y : Term n) :
    Proof [] (.imp (validF selector h y)
      (validF selector h (B.Internal.nodeT 4 [i,y]))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [sat,sat_valid,sat_valid]
  exact gen (val ρ i)

/-- Genuinely quantified regression. For arbitrary internal height
and variable name, every challenged label is answered in one pair
of masks. -/
theorem allReflexivePA (h i : Term n) :
    Proof [] (validF selector h (B.Internal.nodeT 4 [i,B.Internal.nodeT 0 [i,i]])) :=
  (genPA h i (B.Internal.nodeT 0 [i,i])).mp (Choice.reflPA selector h i)

#print axioms collect
#print axioms genAt
#print axioms genPA
#print axioms allReflexivePA
end LTF.H6.Tower
