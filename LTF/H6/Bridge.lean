import LTF.H6.Tower

/-! Erase the selector decorations from actual diagrams. The target
uses the original Endpoint.Signs clauses on the name domain. The same
visitation and sign masks work at each challenge. No assumption on
the selector is needed for erasure. -/
namespace LTF.H6.Bridge
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.I.Lines (valid interpreted)
open Tower (names kept)
open Descent (D0 R0)
open LaverReflection (slot N)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] {D : M → Prop} {W : Choice.Choices M}
variable {b p s c e : M}

theorem erase (f : Choice.Mask D W b p s) :
    Descent.Diagram D Names.mem b p s := by
  intro a v h
  obtain ⟨_,atom,conn,bind⟩ := f a v h
  refine ⟨atom,conn,?_⟩
  intro i y eq
  constructor
  · intro yes x hx dx
    obtain ⟨u,d,seen,sign⟩ := (bind i y eq).1 yes x (.inl hx) dx
    exact ⟨u,d.1,seen,sign⟩
  · intro no
    obtain ⟨x,dx,_,u,d,seen,bad⟩ := (bind i y eq).2 no
    exact ⟨x,dx,u,d.1,seen,bad⟩

theorem positive (f : Choice.Positive D W c e) : Descent.Positive D Names.mem c e := by
  intro b
  obtain ⟨p,s,hit,yes,a⟩ := f b
  exact ⟨p,s,hit,yes,erase a⟩

/-- In particular the positive reading implies the ordinary
interpretation at arbitrary, possibly nonstandard formula codes. -/
theorem validAt (f : Choice.Valid D W c) :
    ∀ e, Descent.Admits D e → Descent.Positive D Names.mem c e :=
  fun e he => positive (f e he)

variable [IsPA M]

theorem retained {h : M} {w : Form 4}
    (f : Choice.Mask (names (S h)) (Choice.chart (kept w)) b p s) :
    Descent.Return (names h) p s := by
  intro i y v hv hit no
  obtain ⟨x,_,sel,u,d,seen,bad⟩ := ((f _ _ hit).2.2.2 i y rfl).2 no
  exact ⟨x,((Tower.keptAt w i y v x).mpr sel).2 h hv,u,d.1,seen,bad⟩

/-- Pass the ordinary consumer the very same challenge and sign
mask. Only visits outside the lower assignment domain are removed. -/
theorem restrict {h : M} {w : Form 4}
    (f : Choice.Mask (names (S h)) (Choice.chart (kept w)) b p s) :
    ∃ u, Descent.Filter (names h) p u ∧ Descent.Diagram (names h) Names.mem b u s := by
  obtain ⟨u,g⟩ := Descent.filterMask (Tower.defined h) p
  exact ⟨u,g,Descent.restrictMask (fun _ => Names.inc) (erase f) (retained f) g⟩

theorem bottomAt (w : Form 4) (σ : Fin 7 → M) :
    sat σ (Tower.bottom w) → sat σ Descent.bottom := by
  rw [Tower.bottom,Choice.holdsAt,Descent.bottomAt]
  exact validAt

theorem bottom {Γ : Context 7} (w : Form 4) :
    Proof Γ (.imp (Tower.bottom w) Descent.bottom) := by
  apply I.consequence
  intro A ops pa σ _
  exact bottomAt w σ

theorem conclusion {Γ : Context 7} (w : Form 4) :
    Proof Γ (.imp (valid (Tower.bottom w)) (valid Descent.bottom)) := by
  apply I.consequence
  intro A ops pa σ _
  let ρ : Fin 6 → A := fun i => σ i.succ
  have sp : σ = ext (σ 0) ρ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [sp]
  intro f suffix q check
  apply (I.sat_skip ρ _ q Descent.bottom).mpr
  apply bottomAt w
  exact (I.sat_skip ρ _ q _).mp (f suffix q check)

/-- Both the input instance and its translation witness survive. -/
theorem readout {Γ : Context 6} (w : Form 4) :
    Proof Γ (.imp (interpreted (Tower.bottom w)) (interpreted Descent.bottom)) := by
  apply I.consequence
  intro A ops pa ρ _ f
  simp only [interpreted,sat_ex,sat_and,I.sat_skip] at f ⊢
  obtain ⟨u,q,a,d,t⟩ := f
  exact ⟨u,q,a,d,bottomAt w (ext q ρ) t⟩

theorem level {Γ : Context 8} (w : Form 4) (t : Term 8) :
    Proof Γ (.imp ((Tower.level w).inst t) ((Descent.ordinary D0 R0).inst t)) := by
  apply I.consequence
  intro A ops pa ρ _ f
  rw [sat_inst] at f ⊢
  apply (Descent.atSuffixAt _ ρ _).mpr
  intro suffix q checked
  have yes := (Descent.atSuffixAt _ ρ _).mp f suffix q checked
  apply (Descent.ordinaryAt D0 R0 ρ _ q).mpr
  rw [Descent.domainAt,Descent.edgeAt]
  rw [Choice.holdsAt] at yes
  exact validAt yes

/-- Feed ordinary Endpoint.Signs.holds after the full internal
descent, with the actual checked suffix still in the context. -/
theorem descend {Γ : Context 8} (w : Form 4) (t : Term 8)
    (top : Proof Γ ((Tower.level (kept w)).inst t)) :
    Proof Γ (valid Descent.bottom).lift :=
  Descent.zero.mp ((level _ _).mp
    (G.Derivation.descend _ t (Tower.back w) top))

#print axioms erase
#print axioms restrict
#print axioms bottom
#print axioms conclusion
#print axioms readout
#print axioms level
#print axioms descend
end LTF.H6.Bridge