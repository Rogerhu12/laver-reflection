import LTF.H6.FreeGen
import LTF.H6.FreePersistent
import LTF.H6.Copy
import LTF.H6.ToFree

/-! Recode one valuation. The masks contain leaf decisions only, so
the whole compatible prefix must be pulled back in order to transport
a forced formula. Least updates avoid the root being replaced. -/
namespace LTF.H6.Free
open Laver.Arith
open LTF.A.Model
open Tower (selector names)
open Choice (Next chart atomT changeF)
open Diagonal (atom)
open Assignment (Change)
open Copy (Same Image copyAt equivalent smaller avoid permit moveNext ask)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
variable {D : M → Prop} {v e q b p s r t i y x a u w : M}

theorem copyForces {P : Prop} (pos : Image v e q p r) (neg : Image v e q s t)
    (step : Copy.Row v e q a u w) (g : Forces p s a w P) : Forces r t a u P := by
  intro z h
  apply g z
  refine ⟨h.1,?_⟩
  intro c hc
  have k : Copy.Row v e q c u w := by
    rcases lt_succ.mp hc with l | eq
    · exact smaller step l
    · exact eq.symm ▸ step
  exact ⟨fun hit => (h.2 c hc).1 ((copyAt pos k).mpr hit),
    fun hit => (h.2 c hc).2 ((copyAt neg k).mpr hit)⟩

theorem recode (sm : lt v e) (h : Same e v)
    (f : Mask D (chart selector) (Copy.budget e q b) p s)
    (pos : Image v e q p r) (neg : Image v e q s t) :
    Mask D (chart selector) b r t := by
  intro a u hit
  have src : ∃ w, Copy.Row v e q a u w ∧ (mark p a w ∨ mark s a w) := by
    rcases hit with l | k
    · obtain ⟨w,step,m⟩ := Copy.source pos l
      exact ⟨w,step,.inl m⟩
    · obtain ⟨w,step,m⟩ := Copy.source neg k
      exact ⟨w,step,.inr m⟩
  obtain ⟨w,step,old⟩ := src
  have hw := equivalent h step
  have yes := copyAt pos step
  have no := copyAt neg step
  obtain ⟨leaf,atomOld,bind⟩ := f a w old
  refine ⟨leaf,?_,?_⟩
  · intro j k x z hx hz
    have g := atomOld j k x z ((hw j x).mp hx) ((hw k z).mp hz)
    constructor
    · intro eq
      exact ⟨fun m => (g.1 eq).1 (yes.mp m),fun m => (g.1 eq).2 (no.mp m)⟩
    · intro eq
      exact ⟨fun m => (g.2 eq).1 (yes.mp m),fun m => (g.2 eq).2 (no.mp m)⟩
  · intro i y eq
    subst a
    constructor
    · intro m x hx dx
      obtain ⟨d,k,g⟩ := (bind i y rfl).1 (yes.mp m) x (ask step hx) dx
      have child : Copy.Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨d,moveNext hw k,copyForces pos neg child g⟩
    · intro m
      obtain ⟨x,dx,sel,d,k,g⟩ := (bind i y rfl).2 (no.mp m)
      have child : Copy.Row v e q y d d := .inl ⟨avoid sm h k,rfl⟩
      exact ⟨x,dx,permit sm h step sel,d,moveNext hw k,copyForces pos neg child g⟩

theorem enlarge {P : Prop} (sm : le v e) (h : Same e v)
    (k : ∀ b, ∃ p s, Mask D (chart selector) b p s ∧ Forces p s q v P) :
    ∀ b, ∃ p s, Mask D (chart selector) b p s ∧ Forces p s q e P := by
  rcases sm with l|eq
  · intro b
    obtain ⟨p,s,f,g⟩ := k (Copy.budget e q b)
    obtain ⟨r,pos⟩ := Copy.copy v e q p
    obtain ⟨t,neg⟩ := Copy.copy v e q s
    have start : Copy.Row v e q q e v := .inr ⟨rfl,rfl,le_refl _⟩
    exact ⟨r,t,recode l h f pos neg,copyForces pos neg start g⟩
  · exact eq ▸ k

/-- Elimination into every code representing this updated assignment. -/
theorem instantiate (f : Positive D (chart selector) (atom 4 i y) e)
    (dx : D x) (k : Change e i x v) :
    Positive D (chart selector) y v := by
  obtain ⟨d,r⟩ := Choice.nextExists e i x
  have small : le d v := le_of_not_lt (fun z => r.2 _ z k)
  exact enlarge (P := True) small (Copy.updates k r.1) (positiveInstance f dx r)

theorem eliminate (f : Valid D (chart selector) (atom 4 i y)) :
    Valid D (chart selector) y := by
  intro e he
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  exact instantiate (f e he) (he i x hx) ⟨hx,fun _ _ _ h => h⟩

theorem allAt {h : M} :
    Positive (names h) (chart selector) (atom 4 i y) e ↔
      ∀ x, Names.domain x h → ∀ v, Change e i x v → Positive (names h) (chart selector) y v :=
  ⟨fun f _ dx _ k => instantiate f dx k,fun g => genAt i (fun x dx v k => g x dx v k.1)⟩

theorem instantiatePA (h i y e x v : Term n) :
    Proof [] (.imp (positiveF selector h (atomT 4 i y) e)
      (.imp (Names.Code.domF x h) (.imp (changeF e i x v) (positiveF selector h y v)))) := by
  apply I.consequence
  intro A ops pa ρ _
  simp only [sat,sat_positive,Choice.sat_change,Names.Code.sat_dom,Choice.val_atom]
  exact fun f dx k => instantiate f dx k

theorem universalPA (h i y : Term n) :
    Proof [] (.iff (validF selector h (atomT 4 i y)) (validF selector h y)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_iff,sat_valid,sat_valid,Choice.val_atom]
  exact ⟨eliminate,gen (val ρ i)⟩

/-- The implication is in the object language. Here the internal
formation certificate, even at nonstandard depth, ensures a decision
at the least spelling of the unchanged valuation. -/
theorem sameName {h : M} (i : M) (body : BoolSigns.Boolean y) :
    Valid (names h) (chart selector) (atom 3 (atom 4 i y) y) := by
  intro e he
  obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
  have self : Change e i x e := ⟨hx,fun _ _ _ u => u⟩
  obtain ⟨v,d⟩ := Choice.nextExists e i x
  have bound := lt_succ_self (atom 3 (atom 4 i y) y)
  rcases BoolSigns.decideBoolean selector h v y body with pos | neg
  · have sm : le v e := le_of_not_lt fun l => d.2 e l self
    have a : Positive (names h) (chart selector) y e :=
      enlarge (P := True) sm (Copy.updates self d.1) (ofChoice pos)
    intro b
    obtain ⟨p,s,m,g⟩ := a b
    refine ⟨p,s,m,fun t u => iff_true_intro ((u.imp bound).mpr fun _ => ?_)⟩
    exact (g t (u.atCode (lt_trans (Choice.rightSmall 3 (atom 4 i y) y) bound))).mpr trivial
  · have a := negativeAll (he i x hx) (Tower.available i y e i x hx) d (ofNegative neg)
    intro b
    obtain ⟨p,s,m,g⟩ := a b
    refine ⟨p,s,m,fun t u => iff_true_intro ((u.imp bound).mpr fun f => ?_)⟩
    exact ((g t (u.atCode (lt_trans (Choice.leftSmall 3 (atom 4 i y) y) bound))).mp f).elim

theorem sameNamePA (h i y : Term n) :
    Proof [] (.imp (BoolSigns.booleanF y)
      (validF selector h (atomT 3 (atomT 4 i y) y))) := by
  apply I.consequence
  intro N o pa ρ _
  rw [sat,BoolSigns.sat_boolean,sat_valid,Choice.val_atom,Choice.val_atom]
  exact sameName (val ρ i)

#print axioms sameNamePA
#print axioms recode
#print axioms allAt
#print axioms instantiatePA
#print axioms universalPA
end LTF.H6.Free
