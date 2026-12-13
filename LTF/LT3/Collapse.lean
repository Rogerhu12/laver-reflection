import LTF.LT3.Zero
import LTF.L1.Top

/-! The fixed edge admits no raw Kuratowski pairs. In particular the
test called equality by Top.interpret fails even at equal labels.
Everything below is uniform in the eight ambient slots. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a edge)
open LTF.L1
open LTF.Endpoint.Raw (two double reads well sim)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def base (k : Nat) (σ : Fin (8+k) → M) : Fin 8 → M := fun i => σ (param k i)

omit [Ops M] in
private theorem pop (k : Nat) (σ : Fin (8+k) → M) (x : M) :
    base (k+1) (ext x σ) = base k σ := rfl

theorem unary (k : Nat) (σ : Fin (8+k) → M) (p : Form 9) (i : Fin (8+k)) :
    sat σ (Rows.un k p i) ↔ sat (ext (σ i) (base k σ)) p := by
  rw [Rows.un,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ p)
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

private theorem binary (k : Nat) (σ : Fin (8+k) → M) (p : Form 10)
    (i j : Fin (8+k)) :
    sat σ (Rows.rel k p i j) ↔ sat (ext (σ i) (ext (σ j) (base k σ))) p := by
  rw [Rows.rel,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ p)
  funext l
  refine Fin.cases ?_ (fun u => ?_) l
  · rfl
  refine Fin.cases ?_ (fun _ => ?_) u <;> rfl

private theorem relEq : two = Rows.rel := rfl

private def doubleFor (s : Form 10) (ρ : Fin 8 → M) (x y z : M) :=
  ∀ v, sat (ext v (ext z ρ)) s ↔ (v ≠ x → v = y)

def Double (ρ : Fin 8 → M) (x y z : M) := doubleFor edge ρ x y z

private theorem doubleAt (s : Form 10) (k : Nat) (σ : Fin (8+k) → M) (i j z : Fin (8+k)) :
    sat σ (double s k i j z) ↔ doubleFor s (base k σ) (σ i) (σ j) (σ z) := by
  simp only [double,relEq,sat,sat_iff,binary (k+1),pop k]
  <;> rfl

private theorem unpackPair (s : Form 10) (ρ : Fin 8 → M) (x y : M)
    (h : sat (ext x (ext y ρ)) (sim s)) :
    ∃ b c w, doubleFor s ρ x x b ∧ doubleFor s ρ x y c ∧ doubleFor s ρ b c w := by
  rw [sim,sat_ex] at h
  obtain ⟨z,hz⟩ := h
  have hread := ((sat_and ..).mp hz).2
  simp only [reads,sat_ex,sat_and] at hread
  obtain ⟨w,_,b,c,hb,hc,hw⟩ := hread
  let σ := ext c (ext b (ext w (ext z (ext x (ext y ρ)))))
  exact ⟨b,c,w,(doubleAt s 6 σ 4 4 1).mp hb,(doubleAt s 6 σ 4 5 0).mp hc,
    (doubleAt s 6 σ 1 0 2).mp hw⟩

private theorem wellAt (s : Form 10) (ρ : Fin 8 → M) (x : M)
    (take : ∀ z y, sat (ext y (ext z ρ)) s → sat (ext bottom (ext z ρ)) s)
    (stop : ∀ y, ¬ sat (ext y (ext bottom ρ)) s) : sat (ext x ρ) (well s) := by
  simp only [well,relEq,sat,sat_ex,sat_and,binary 2,binary 3,binary 4,pop 0,pop 1,pop 2,pop 3]
  rintro ⟨z,hz,step⟩
  obtain ⟨u,_,hu⟩ := step bottom (take z x hz)
  exact stop u hu

variable [IsPA M]

omit [IsPA M] in
private theorem nonemptyRow {ρ : Fin 8 → M} {x y z : M} (h : Double ρ x y z) :
    sat (ext x (ext z ρ)) edge := (h x).mpr (fun n => (n rfl).elim)

theorem noPair (ρ : Fin 8 → M) (x y b c w : M)
    (hb : Double ρ x x b) (hc : Double ρ x y c) (hw : Double ρ b c w) : False := by
  have left : bottom ≠ b := by
    intro eq
    exact empty ρ x (eq.symm ▸ nonemptyRow hb)
  have right := (hw bottom).mp (common ρ w b (nonemptyRow hw)) left
  exact empty ρ x (right.symm ▸ nonemptyRow hc)

theorem noSim (ρ : Fin 8 → M) (x y : M) : ¬ sat (ext x (ext y ρ)) a.sim := by
  intro h
  obtain ⟨b,c,w,hb,hc,hw⟩ := unpackPair edge ρ x y h
  exact noPair ρ x y b c w hb hc hw

theorem noEq (k : Nat) (σ : Fin (8+k) → M) (i j : Fin (8+k)) :
    ¬ sat σ (Rows.rel k a.sim i j) :=
  fun h => noSim _ _ _ ((binary k σ a.sim i j).mp h)

theorem noMem (k : Nat) (σ : Fin (8+k) → M) (i j : Fin (8+k)) :
    ¬ sat σ (Top.member a k i j) := by
  intro h
  rw [Top.member,sat_ex] at h
  obtain ⟨x,hx⟩ := h
  rw [sat_and,sat_and] at hx
  exact noEq (k+1) (ext x σ) 0 i.succ hx.2.2

/-- A falling row containing anything contains bottom. At that
point its predecessor condition is impossible. -/
theorem upper (ρ : Fin 8 → M) (x : M) : sat (ext x ρ) a.upper := by
  exact wellAt edge ρ x (common ρ) (empty ρ)

theorem typed (k : Nat) (σ : Fin (8+k) → M) (i : Fin (8+k)) :
    sat σ (Rows.un k a.upper i) := (unary k σ _ i).mpr (upper _ _)

private theorem reject (s : Form 10)
    (deny : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N) (x y : N),
      ¬ sat (ext x (ext y ρ)) s) : Proof [] (.neg s) := by
  apply I.consequence
  intro N _ _ σ _ h
  let ρ : Fin 8 → N := fun i => σ i.succ.succ
  have eq : σ = ext (σ 0) (ext (σ 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [eq] at h
  exact deny N ρ (σ 0) (σ 1) h

theorem noEquality : Proof [] (.neg a.sim) := reject _ (fun _ _ _ => noSim)

theorem noOrder : Proof [] (.neg (Top.ordered a)) :=
  I.consequence fun _ _ _ σ _ => noMem 6 σ 4 3

end LTF.LT3
