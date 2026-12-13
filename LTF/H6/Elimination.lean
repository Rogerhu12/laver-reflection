import LTF.H6.Generalize
import LTF.H6.Copy

/-! Universal instantiation at arbitrary (including nonleast)
assignment codes. Generalization and elimination thus recover both
directions of the rule on valid formulas, for all internal codes. -/
namespace LTF.H6.Copy
open Laver.Arith
open LTF.A.Model
open Tower (selector names)
open Choice (Next Positive Mask chart atomT positiveF changeF validF)
open Diagonal (atom)
open Assignment (Change)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {D : M → Prop} {v e q b p s r t i y x : M}

theorem transport (sm : lt v e) (h : Same e v)
    (f : Mask D (chart selector) (budget e q b) p s)
    (seen : Image v e q p r) (sign : Image v e q s t) :
    Mask D (chart selector) b r t := by
  intro a u hit
  obtain ⟨w,step,old⟩ := source seen hit
  have hw := equivalent h step
  have yes := copyAt sign step
  obtain ⟨ctor,atomOld,conn,bind⟩ := f a w old
  refine ⟨ctor,?_,?_,?_⟩
  · intro j k x z hx hz
    have g := atomOld j k x z ((hw j x).mp hx) ((hw k z).mp hz)
    exact ⟨fun eq => yes.trans (g.1 eq),fun eq => yes.trans (g.2 eq)⟩
  · intro x
    constructor
    · intro eq
      subst a
      obtain ⟨visit,m⟩ := (conn x).1 rfl
      have nextRow := smaller step (Choice.negSmall x)
      exact ⟨(copyAt seen nextRow).mpr visit,
        yes.trans (m.trans (not_congr (copyAt sign nextRow).symm))⟩
    · intro z eq
      subst a
      obtain ⟨left,right,m⟩ := (conn x).2 z rfl
      have leftRow := smaller step (Choice.leftSmall 3 x z)
      have rightRow := smaller step (Choice.rightSmall 3 x z)
      exact ⟨(copyAt seen leftRow).mpr left,(copyAt seen rightRow).mpr right,
        yes.trans (m.trans (imp_congr (copyAt sign leftRow).symm
          (copyAt sign rightRow).symm))⟩
  · intro i y eq
    subst a
    constructor
    · intro pos x hx dx
      obtain ⟨d,k,visit,m⟩ := (bind i y rfl).1 (yes.mp pos) x (ask step hx) dx
      have child : Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨d,moveNext hw k,(copyAt seen child).mpr visit,(copyAt sign child).mpr m⟩
    · intro no
      obtain ⟨x,dx,sel,d,k,visit,m⟩ := (bind i y rfl).2 (fun g => no (yes.mpr g))
      have child : Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨x,dx,permit sm h step sel,d,moveNext hw k,
        (copyAt seen child).mpr visit,fun z => m ((copyAt sign child).mp z)⟩

theorem enlarge (sm : le v e) (h : Same e v) (k : Positive D (chart selector) q v) :
    Positive D (chart selector) q e := by
  rcases sm with l|eq
  · intro b
    obtain ⟨p,s,cp,cs,f⟩ := k (budget e q b)
    obtain ⟨r,seen⟩ := copy v e q p
    obtain ⟨t,sign⟩ := copy v e q s
    have start : Row v e q q e v := .inr ⟨rfl,rfl,le_refl _⟩
    exact ⟨r,t,(copyAt seen start).mpr cp,(copyAt sign start).mpr cs,
      transport l h f seen sign⟩
  · exact eq ▸ k

theorem weaken {W : Choice.Choices M} {k : M} (l : le b k) (f : Mask D W k p s) :
    Mask D W b p s := by
  intro c z hit
  obtain ⟨ctor,atms,conn,bind⟩ := f c z hit
  refine ⟨ctor,atms,conn,?_⟩
  intro i y eq
  exact ⟨fun pos x hx => (bind i y eq).1 pos x
    (hx.imp_left (fun g => lt_of_lt_of_le g l)),(bind i y eq).2⟩

theorem specializeNext {W : Choice.Choices M}
    (f : Positive D W (atom 4 i y) e) (dx : D x) (k : Next e i x v) :
    Positive D W y v := by
  intro b
  obtain ⟨p,s,hit,yes,g⟩ := f (add b (S x))
  have small : lt x (add b (S x)) := lt_of_lt_of_le (lt_succ_self x) (le_add_left _ _)
  obtain ⟨d,r,h,t⟩ := ((g _ _ hit).2.2.2 i y rfl).1 yes x (.inl small) dx
  obtain rfl := Choice.nextUnique k r
  exact ⟨p,s,h,t,weaken (le_add_right _ _) g⟩

/-- Any update can be used by a consumer, even when its code is
different from the least code used in both mask clauses. -/
theorem instantiate (f : Positive D (chart selector) (atom 4 i y) e)
    (dx : D x) (k : Change e i x v) :
    Positive D (chart selector) y v := by
  obtain ⟨d,r⟩ := Choice.nextExists e i x
  have small : le d v := le_of_not_lt (fun z => r.2 _ z k)
  exact enlarge small (updates k r.1) (specializeNext f dx r)

theorem eliminate (f : Choice.Valid D (chart selector) (atom 4 i y)) :
    Choice.Valid D (chart selector) y := by
  intro e he
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  exact instantiate (f e he) (he i x hx) ⟨hx,fun _ _ _ h => h⟩

theorem instantiatePA (h i y e x v : Term n) :
    Proof [] (.imp (positiveF selector h (atomT 4 i y) e)
      (.imp (Names.Code.domF x h) (.imp (changeF e i x v) (positiveF selector h y v)))) := by
  apply I.consequence
  intro A ops pa ρ _
  simp only [sat,Choice.sat_positive,Choice.sat_change,Names.Code.sat_dom,Choice.val_atom]
  exact fun f dx k => instantiate f dx k

theorem universalPA (h i y : Term n) :
    Proof [] (.iff (validF selector h (atomT 4 i y)) (validF selector h y)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_iff,Choice.sat_valid,Choice.sat_valid,Choice.val_atom]
  exact ⟨eliminate,Tower.gen (val ρ i)⟩

#print axioms transport
#print axioms enlarge
#print axioms instantiate
#print axioms instantiatePA
#print axioms universalPA
end LTF.H6.Copy