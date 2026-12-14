import LTF.H6.Agreement
import LTF.H6.Interpretation

/-! Stable choices and adjacent descent.

The selector is a single PA formula, independent of the current level.
A permitted counterexample must be a label at every level supporting
the current assignment. Upper diagrams are pruned only at assignments
that cease to be admitted. The sign mask and the least update at each
retained edge stay unchanged.
-/
namespace LTF.H6.Tower
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (slot N arr no both each eqn eitherF someF)

set_option maxRecDepth 4096

/-- Input slots i,y,e,x, in order from zero. -/
def kept (w : Form 4) : Form 4 :=
  .and w (.all (.imp (Signs.assignment (worldAt (slot 4)) (slot 1) 5)
    (Names.Code.domF (.var 4) (.var 0))))

def widen {n : Nat} (z : Term n) : Term n :=
  G.UnitPA.pack (Laver.Arith.next (.mul (.num 2) (.pow (.num 2) z)))
    (Laver.Arith.next (Laver.Arith.next z))

def budget : Form 4 :=
  let z : Term 4 := Laver.Arith.next (Laver.Arith.next (.add (.var 2) (.var 1)))
  .lt (.var 3) (widen (widen z))

def selector : Form 4 := kept budget

def level (w : Form 4) : Form 9 :=
  Descent.atSuffix (Choice.holds (slot 8) w (slot 9) 10)

def bottom (w : Form 4) : Form 7 :=
  Choice.holds (N 0) w (slot 6) 7

variable {M : Type} [Ops M] [IsPA M]

def names (h : M) := fun x => Names.domain x h

theorem keptAt (w : Form 4) (i y e x : M) :
    Choice.chart w i y e x ∧
      (∀ h, Assignment.Admissible (names h) e → Names.domain x h) ↔
      Choice.chart (kept w) i y e x := by
  simp only [Choice.chart,kept,sat_and,sat,Signs.assignment,worldAt,Diagonal.world,
    Signs.value,Signs.get,each,arr,eitherF,no,eqn,both,someF,sat_ex,sat_read,Names.Code.sat_dom]
  <;> rfl

def cap (z : M) := pair (S (mul (num 2) (pow (num 2) z))) (S (S z))
def lim (z : M) := cap (cap z)

theorem lt_cap (z : M) : lt z (cap z) :=
  lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) (snd_lt_pair _ _))

theorem lt_lim (z : M) : lt z (lim z) :=
  lt_trans (lt_cap _) (lt_cap _)

theorem eligible (i y e x : M) :
    Choice.chart selector i y e x ↔ lt x (lim (S (S (add e y)))) ∧
      ∀ h, Assignment.Admissible (names h) e → Names.domain x h :=
  (keptAt budget i y e x).symm

/-- In particular the selector cannot be empty. It covers every
variable, including the default value at missing positions. -/
theorem available (i y e j x : M) (hx : Diagonal.Lookup e j x) :
    Choice.chart selector i y e x := by
  refine (eligible i y e x).mpr ⟨?_,fun h a => a j x hx⟩
  refine lt_trans ?_ (lt_lim _)
  by_cases r : Gets e j x
  · obtain ⟨z,_,d⟩ := r
    have b := lt_of_lt_of_le (fst_lt_pair x z) (lt_succ.mp d.2.1)
    exact lt_trans (lt_trans (lt_of_lt_of_le b (le_add_right e y)) (lt_succ_self _))
      (lt_succ_self _)
  · rw [(hx r).2,numeral 0]
    exact succ_lt_succ (zero_lt_succ _)

theorem nonempty (i y e : M) : ∃ x, Choice.chart selector i y e x := by
  obtain ⟨x,h⟩ := Diagonal.existsLookup e (num 0)
  exact ⟨x,available i y e (num 0) x h⟩

theorem defined (h : M) : Definable (names h) := by
  let ρ : Fin 8 → M := fun _ => num 0
  have d := Descent.cutDef Descent.D0 ρ h
  rw [Descent.domainAt] at d
  exact d

/-- The transfer uses only inclusion, the selector and the local
mask equations. No hypothesis asserts agreement of two diagrams. -/
theorem restrict {w : Form 4} {h b p s u : M}
    (a : Choice.Mask (names (S h)) (Choice.chart (kept w)) b p s)
    (mask : Descent.Filter (names h) p u) :
    Choice.Mask (names h) (Choice.chart (kept w)) b u s := by
  intro c e hit
  obtain ⟨old,he⟩ := (mask _ _).mp hit
  obtain ⟨typed,atom,prop,bind⟩ := a _ _ old
  refine ⟨typed,atom,?_,?_⟩
  · intro x
    constructor
    · intro eq
      have k := (prop x).1 eq
      exact ⟨(mask x e).mpr ⟨k.1,he⟩,k.2⟩
    · intro y eq
      obtain ⟨hx,hy,k⟩ := (prop x).2 y eq
      exact ⟨(mask x e).mpr ⟨hx,he⟩,(mask y e).mpr ⟨hy,he⟩,k⟩
  · intro i y eq
    constructor
    · intro pos x hx low
      obtain ⟨v,d,k,f⟩ := (bind i y eq).1 pos x hx (Names.inc low)
      have ok : Assignment.Admissible (names h) v := Assignment.preserves (D := names h) he low d.1
      exact ⟨v,d,(mask y v).mpr ⟨k,ok⟩,f⟩
    · intro neg
      obtain ⟨x,_,sel,v,d,k,f⟩ := (bind i y eq).2 neg
      have low : names h x := ((keptAt w i y e x).mpr sel).2 h he
      have ok : Assignment.Admissible (names h) v := Assignment.preserves (D := names h) he low d.1
      exact ⟨x,low,sel,v,d,(mask y v).mpr ⟨k,ok⟩,f⟩

theorem lower {w : Form 4} {h q : M}
    (a : Choice.Valid (names (S h)) (Choice.chart (kept w)) q) :
    Choice.Valid (names h) (Choice.chart (kept w)) q := by
  intro e he b
  have hu : Assignment.Admissible (names (S h)) e :=
    fun i x hx => Names.inc (he i x hx)
  obtain ⟨p,s,hp,hs,k⟩ := a e hu b
  obtain ⟨u,mask⟩ := Descent.filterMask (defined h) p
  exact ⟨u,s,(mask q e).mpr ⟨hp,he⟩,hs,restrict k mask⟩

/-- The same checked c is retained from the arbitrary suffix.
The statement is open in all eight slots. -/
theorem back {Γ : Context 8} (w : Form 4) :
    Proof Γ (G.Derivation.backward (level (kept w))) := by
  apply I.consequence
  intro A ops pa ρ _
  apply (Descent.backwardAt _ ρ).mpr
  intro h high
  apply (Descent.atSuffixAt _ ρ h).mpr
  intro suffix c checked
  have yes := (Descent.atSuffixAt _ ρ (S h)).mp high suffix c checked
  apply (Choice.holdsAt _ (slot 8) (kept w) (slot 9)).mpr
  apply lower (h := h) (q := c) (w := w)
  exact (Choice.holdsAt (ext c (ext (S h) ρ)) (slot 8) (kept w) (slot 9)).mp yes

theorem zero {Γ : Context 8} (w : Form 4) :
    Proof Γ (.imp ((level w).inst (.num 0)) (I.Lines.valid (bottom w)).lift) := by
  apply I.consequence
  intro A ops pa ρ _ high
  let σ : Fin 6 → A := fun i => ρ i.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split,sat_inst,level,Descent.atSuffixAt,sat_lift] at high
  rw [split,sat_lift,I.Lines.valid,sat,sat]
  intro suf q
  rw [sat,I.Lines.prf,I.sat_skip]
  intro checked
  have y := high suf q checked
  rw [bottom,Choice.holdsAt]
  rw [Choice.holdsAt] at y
  exact y

theorem descend {Γ : Context 8} (w : Form 4) (t : Term 8)
    (top : Proof Γ ((level (kept w)).inst t)) :
    Proof Γ (I.Lines.valid (bottom (kept w))).lift :=
  (zero _).mp (G.Derivation.descend _ t (back w) top)

theorem allLevels : Proof [] (G.Derivation.backward (level selector)) := back budget

#print axioms nonempty
#print axioms lower
#print axioms zero
#print axioms allLevels
#print axioms descend
end LTF.H6.Tower
