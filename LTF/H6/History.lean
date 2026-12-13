import LTF.H6.Adjacent
import LTF.G.UnitCells

/-!
# The actual numeral history in the upper quotient

An internally coded list runs from the empty ordinal through the
arbitrary PA value m. Every link uses the two neighboring entries of
that list and the original set-theoretic successor formula.
-/
namespace LTF.H6.History
open Laver.Arith
open LTF.A.Model
open LTF.L1
open LTF.L1.Rows (un rel atUn atRel env pop)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.H6.Names (ord mem)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def beta (k : M) := ord (num 0) k

/-- Build a segment at an arbitrary offset, so that prepending a cell
does not require reversing an internally long list. -/
def Segment (l : M) :=
  ∀ b, ∃ h, Drops h l (num 0) ∧ ∀ j, lt j l → Gets h j (beta (add b j))

private theorem segmentDef : Definable (Segment (M := M)) := by
  unfold Segment Gets Drops DropClosed mark bit beta ord pair S
  definable

variable [IsPA M]

theorem segment (l : M) : Segment l := by
  apply induction_on l segmentDef
  · intro b
    exact ⟨num 0,drops_start _,fun j h => (not_lt_zero j h).elim⟩
  · intro t ih b
    obtain ⟨h,tail,read⟩ := ih (S b)
    refine ⟨pair (beta b) h,drops_next _ tail,?_⟩
    intro j hj
    rcases zero_or_succ j with rfl | ⟨i,rfl⟩
    · rw [add_zero]
      exact gets_first _ _
    have small : lt i t := by
      rcases lt_succ.mp hj with lt | eq
      · exact lt_trans (lt_succ_self _) lt
      · rw [← eq]
        exact lt_succ_self _
    rw [add_succ,← succ_add]
    exact gets_next _ (read i small)

theorem list (m : M) :
    ∃ h, Drops h (S m) (num 0) ∧ ∀ j, le j m → Gets h j (beta j) := by
  obtain ⟨h,last,rd⟩ := segment (S m) (num 0)
  refine ⟨h,last,fun j hj => ?_⟩
  have e := rd j (lt_succ.mpr hj)
  rwa [zero_add] at e

theorem below (x k : M) : mem x (beta k) ↔ ∃ i, lt i k ∧ x = beta i := by
  rw [beta,Names.mem_ord]
  constructor
  · rintro ⟨i,j,eq,d⟩
    rcases d with h|⟨rfl,h⟩
    · exact (not_lt_zero i h).elim
    · exact ⟨j,h,eq⟩
  · rintro ⟨j,h,eq⟩
    exact ⟨num 0,j,eq,.inr ⟨rfl,h⟩⟩

theorem empty (x : M) : ¬ mem x (beta (num 0)) := by
  intro h
  obtain ⟨i,hi,_⟩ := (below ..).mp h
  exact not_lt_zero i hi

theorem successor (k x : M) : mem x (beta (S k)) ↔ mem x (beta k) ∨ x = beta k := by
  rw [below,below]
  constructor
  · rintro ⟨j,h,e⟩
    rcases lt_succ.mp h with q|rfl
    · exact .inl ⟨j,q,e⟩
    · exact .inr e
  · rintro (⟨j,q,e⟩|e)
    · exact ⟨j,lt_succ.mpr (.inl q),e⟩
    · exact ⟨k,lt_succ_self k,e⟩

theorem high (j : Nat) (ρ : Fin (8+j) → M) (i : Fin (8+j)) (k : M)
    (eq : ρ i = beta k) : sat ρ (un j a.upper i) := by
  rw [atUn]
  apply (Adjacent.high stage (env j ρ) (ρ i)).mpr
  rw [eq]
  exact Names.finite_dom _ _

theorem member (j : Nat) (ρ : Fin (8+j) → M) (x y : Fin (8+j)) (k : M)
    (hx : sat ρ (un j a.upper x)) (hy : ρ y = beta k) :
    sat ρ (Top.member a j x y) ↔ mem (ρ x) (beta k) := by
  rw [atUn] at hx
  let h := val (env j ρ) stage
  have d : Names.domain (ρ y) (S h) := by rw [hy]; exact Names.finite_dom _ _
  rw [Top.member,sat_ex]
  constructor
  · rintro ⟨z,hz⟩
    rw [sat_and,sat_and,atRel (j+1),atRel (j+1)] at hz
    have eq : z = ρ x := (Adjacent.sim stage (env j ρ) z (ρ x)).mp hz.2.2
    have r := (Adjacent.edge stage (env j ρ) z (ρ y)).mp hz.1
    have hit := (Adjacent.typed d).mp r
    rwa [eq,hy] at hit
  · intro hit
    refine ⟨ρ x,?_⟩
    rw [sat_and,sat_and,atRel (j+1),atRel (j+1),atUn (j+1)]
    have raw := (Adjacent.typed (u := ρ x) d).mpr (by rw [hy]; exact hit)
    exact ⟨(Adjacent.edge stage (env j ρ) (ρ x) (ρ y)).mpr raw,hx,
      (Adjacent.sim stage (env j ρ) (ρ x) (ρ x)).mpr rfl⟩

/-- Verification of the actual empty-set clause in the fresh slot. -/
theorem firstZero (ρ : Fin 16 → M) (hz : ρ 0 = beta (num 0)) :
    sat ρ (Top.interpret a 8 (fun _ => 0) (B.emptyAt 0)) := by
  change sat ρ (.all (.imp (un 9 a.upper 0) (.neg (Top.member a 9 0 1))))
  intro x hx h
  exact empty x ((member 9 (ext x ρ) 0 1 (num 0) hx hz).mp h)

/-- Both directions of the old-elements-or-the-last-element test,
with membership and equality evaluated by the same adjacent data. -/
theorem step (ρ : Fin 18 → M) (k : M) (hx : ρ 1 = beta k) (hy : ρ 0 = beta (S k)) :
    sat ρ (Top.interpret a 10 (fun i => if i = 0 then 1 else 0) (B.succAt 0 1)) := by
  change sat ρ (.all (.imp (un 11 a.upper 0) (.iff (Top.member a 11 0 1)
    (.imp (.neg (Top.member a 11 0 2)) (rel 11 a.sim 0 2)))))
  intro z hz
  rw [sat_iff]
  have x := member 11 (ext z ρ) 0 2 k hz hx
  have y := member 11 (ext z ρ) 0 1 (S k) hz hy
  have eq : sat (ext z (ext (ρ 1) (env 10 ρ))) a.sim ↔ z = ρ 1 :=
    Adjacent.sim stage _ _ _
  change sat (ext z ρ) (Top.member a 11 0 1) ↔
    (¬ sat (ext z ρ) (Top.member a 11 0 2) →
      sat (ext z ρ) (rel 11 a.sim 0 2))
  rw [atRel 11]
  change sat (ext z ρ) (Top.member a 11 0 1) ↔
    (¬ sat (ext z ρ) (Top.member a 11 0 2) →
      sat (ext z (ext (ρ 1) (env 10 ρ))) a.sim)
  rw [x,y,eq,hx,← Classical.or_iff_not_imp_left]
  exact successor k z

theorem history (σ : Fin 14 → M) (e : σ 5 = Names.ord (num 0) (σ 6)) :
    sat σ (L1.Top.name a) := by
  obtain ⟨h,_,rd⟩ := list (σ 6)
  rw [Top.name,sat_ex]
  refine ⟨h,?_⟩
  rw [sat_and,sat_and,sat_read]
  refine ⟨?_,?_,?_⟩
  · change Gets h (σ 6) (σ 5)
    rw [e]
    exact rd _ (le_refl _)
  · rw [Top.first,sat_ex]
    let u := beta (num 0 : M)
    let τ := ext u (ext h σ)
    refine ⟨u,?_⟩
    rw [sat_and,sat_and,sat_read]
    exact ⟨rd _ (zero_le _),high 8 τ 0 (num 0) rfl,firstZero τ rfl⟩
  · rw [Top.chain,sat]
    intro j
    rw [sat]
    intro hj
    have ltj : lt j (σ 6) := hj
    let τ := ext (beta (S j)) (ext (beta j) (ext j (ext h σ)))
    rw [sat_ex]
    refine ⟨beta j,(sat_ex ..).mpr ⟨beta (S j),?_⟩⟩
    rw [sat_and,sat_and,sat_and,sat_and,sat_read,sat_read]
    exact ⟨rd j (.inl ltj),rd (S j) (succ_le_of_lt ltj),
      high 10 τ 1 j rfl,high 10 τ 0 (S j) rfl,step τ j rfl rfl⟩

def identifies : Form 14 :=
  .eq (.var 5) (Names.Code.ordT (.num 0) (.var 6))

theorem namePA {Γ : Context 14} (h : Proof Γ identifies) :
    Proof Γ (Top.name a) := by
  apply I.consequence
  intro N _ _ ρ ctx
  exact history ρ (soundCtx h ρ ctx)

#print axioms segment
#print axioms history
#print axioms namePA
end LTF.H6.History
