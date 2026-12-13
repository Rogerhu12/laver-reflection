import LTF.H6.Language

/-! PA descent through a definable tower, uniformly in the checked
suffix and every conclusion that the checker accepts at that suffix.

The projection to the ordinary reading discards the extra condition on
negative universal nodes. Nothing here asserts that an arbitrary checked
scheme has guarded diagrams. The last theorem identifies the precise
obstruction for an unguarded step. -/
namespace LTF.H6.Descent
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint
open LTF.L1.Rows (pop)
open LTF.I.Lines (Reading)
open LaverReflection (slot inc arr each)

set_option maxRecDepth 4096

variable (D R : Form 10)

def growing : Form 8 :=
  (each fun h => each fun x =>
    arr (Signs.binary Signs.ambient D x h) (Signs.binary Signs.ambient D x (inc h))) 8

def initial : Form 8 :=
  (each fun h => each fun x => each fun y =>
    arr (Signs.binary Signs.ambient R x y)
      (arr (Signs.binary Signs.ambient D y h) (Signs.binary Signs.ambient D x h))) 8

/-- At depth nine the newest index is h. Under the conclusion binder
the original tape suffix is in slot three. -/
def atSuffix (φ : Form 10) : Form 9 :=
  .imp I.Lines.suffix.lift.lift (.all (.imp (B.prfAt (.var 3) (.var 0)) φ))

def level : Form 9 := atSuffix (holds (world D R (slot 8)) (slot 9) 10)
def ordinary : Form 9 := atSuffix (Signs.holds (world D R (slot 8)) (slot 9) 10)

variable {M : Type} [Ops M]

theorem growingAt (ρ : Fin 8 → M) :
    sat ρ (growing D) ↔ ∀ h x, cut D ρ h x → cut D ρ (S h) x := by
  simp only [growing,each,arr,sat,relAt 2,pop 1,pop 0]
  <;> rfl

theorem initialAt (ρ : Fin 8 → M) :
    sat ρ (initial D R) ↔ ∀ h x y, rel R ρ x y → cut D ρ h y → cut D ρ h x := by
  simp only [initial,each,arr,sat,relAt 3,pop 2,pop 1,pop 0]
  <;> rfl

theorem atSuffixAt (φ : Form 10) (ρ : Fin 8 → M) (h : M) :
    sat (ext h ρ) (atSuffix φ) ↔
      (sat ρ I.Lines.suffix.lift → ∀ c, sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE →
        sat (ext c (ext h ρ)) φ) := by
  simp only [atSuffix,sat,sat_lift,I.Lines.prf]
  <;> rfl

theorem backwardAt (φ : Form 9) (ρ : Fin 8 → M) :
    sat ρ (G.Derivation.backward φ) ↔ ∀ h, sat (ext (S h) ρ) φ → sat (ext h ρ) φ := by
  rw [G.Derivation.backward,sat]
  apply forall_congr'
  intro h
  rw [sat,sat_sub]
  have e : (fun i => val (ext h ρ) (succSub 8 i)) = ext (S h) ρ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [e]

theorem adjacent {Γ : Context 8} (inc : Proof Γ (growing D))
    (cl : Proof Γ (initial D R)) : Proof Γ (G.Derivation.backward (level D R)) := by
  apply I.consequence
  intro N ops pa ρ ctx
  have up := (growingAt D ρ).mp (soundCtx inc ρ ctx)
  have down := (initialAt D R ρ).mp (soundCtx cl ρ ctx)
  apply (backwardAt _ ρ).mpr
  intro h high
  apply (atSuffixAt _ ρ h).mpr
  intro suffix c checked
  have yes := (atSuffixAt _ ρ (S h)).mp high suffix c checked
  apply (holdsAt D R ρ h c).mpr
  intro e he
  have ok : Admits (cut D ρ (S h)) e := fun i x j => up h x (he i x j)
  exact transfer (cutDef D ρ h) (up h) (down h) he
    ((holdsAt D R ρ (S h) c).mp yes e ok)

theorem Back (r : Reading) (hr : r.level = level D R)
    (inc : Proof r.selected (growing D))
    (cl : Proof r.selected (initial D R)) : r.Back := by
  rw [Reading.Back,hr]
  exact adjacent D R inc cl

theorem forget (Γ : Context 8) (t : Term 8) :
    Proof Γ (.imp ((level D R).inst t) ((ordinary D R).inst t)) := by
  apply I.consequence
  intro N ops pa ρ _ high
  rw [sat_inst] at high ⊢
  apply (atSuffixAt _ ρ _).mpr
  intro suffix c checked
  have yes := (atSuffixAt _ ρ _).mp high suffix c checked
  apply (ordinaryAt D R ρ _ c).mpr
  intro e he
  exact unmark ((holdsAt D R ρ _ c).mp yes e he)

/-- Internal induction retains the active numeral, tape and trial.
The consumer receives ordinary positive diagrams, without any guard
annotation, at the bottom even for a nonstandard height. -/
theorem descend {Γ : Context 8} (t : Term 8)
    (inc : Proof Γ (growing D)) (cl : Proof Γ (initial D R))
    (top : Proof Γ ((level D R).inst t)) :
    Proof Γ ((ordinary D R).inst (.num 0)) :=
  (forget D R Γ _).mp (G.Derivation.descend _ t (adjacent D R inc cl) top)

section Escape
variable [IsPA M]

/-- If a transfer fails, at a single old assignment and challenge
*every* successful upper diagram has an unguarded negative binder
whose negative children all escape. Witnesses unrelated to that
actual visit or masked with a different sign do not count. -/
theorem escape {L U : M → Prop} {E : M → M → Prop} {q e : M}
    (dl : Definable L) (up : ∀ x, L x → U x)
    (cl : ∀ x z, E x z → L z → L x)
    (he : Admits L e) (upper : Positive U E q e) (bad : ¬ Positive L E q e) :
    ∃ b, (∃ p s, mark p q e ∧ mark s q e ∧ Diagram U E b p s) ∧
      ∀ p s, mark p q e → mark s q e → Diagram U E b p s →
        ∃ i y v, Admits L v ∧ mark p (binary 4 i y) v ∧
          ¬ mark s (binary 4 i y) v ∧ ¬ Guard i y ∧
          ∀ x w, Change v i x w → mark p y w → ¬ mark s y w → ¬ L x := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro b
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨b,upper b,?_⟩
  intro p s hp hs a
  apply Classical.byContradiction
  intro safe
  have back : Return L p s := by
    intro i y v hv visit neg
    apply Classical.byContradiction
    intro out
    apply safe
    refine ⟨i,y,v,hv,visit,neg,?_,?_⟩
    · intro g
      obtain ⟨x,_,w,d,k,f⟩ := ((a _ _ visit).2.2 i y rfl).2 neg
      exact out ⟨x,forceGuard a hv cl g d k f,w,d,k,f⟩
    · intro x w d k f low
      exact out ⟨x,low,w,d,k,f⟩
  obtain ⟨u,mask⟩ := filterMask dl p
  exact miss ⟨u,s,(mask _ _).mpr ⟨hp,he⟩,hs,restrictMask up a back mask⟩

end Escape
#print axioms Back
#print axioms descend
#print axioms escape
end LTF.H6.Descent
