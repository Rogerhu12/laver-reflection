import LTF.Integration.Compare

/-! The same instance in slot 3 of the extended environment is used for
both branches. The period branch uses a single checked ZF input. -/
namespace LTF.B.FromTape
open Laver.Arith (Form Proof Term PA)
open LTF.A.Model
open LTF.I.Direct
open LTF.A.Outer (bin fixed instanceGraph instance_sub)

variable {M : Type} [Ops M] {n : Nat}

def Accepted (d q : M) : Prop :=
  sat (ext d (ext q Fin.elim0)) prfTE

def Ordinary (u v : M) : Prop :=
  sat (ext u (ext v Fin.elim0)) I.Translate.ordinary

def Marked (u : M) : Prop :=
  sat (ext u Fin.elim0) (I.Translation.recognized (.var 0))

def result : Form 5 :=
  .ex (.ex (.and (implementation.translate.sub newRow) (implementation.proof.sub newRow)))

theorem binary (ρ : Fin n → M) (p : Form 2) (a b : Term n) :
    sat ρ (bin p a b) ↔ sat (ext (val ρ a) (ext (val ρ b) Fin.elim0)) p := by
  rw [bin, sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun h => Fin.elim0 h) j
    rfl

theorem result_iff (ρ : Fin 5 → M) :
    sat ρ result ↔ ∃ e v, sat (ext (ρ 1) (ext v Fin.elim0)) I.fixedBackend.translate ∧
      Accepted e v := by
  rw [result, sat_ex]
  apply exists_congr
  intro e
  rw [sat_ex]
  apply exists_congr
  intro v
  rw [sat_and, sat_sub, sat_sub]
  have tr : implementation.translate =
      bin I.fixedBackend.translate (.var 1) (.var 0) := rfl
  have pr : implementation.proof = bin prfTE (.var 2) (.var 0) := rfl
  rw [tr,pr,binary,binary] <;> rfl

theorem marked_iff (ρ : Fin n → M) (t : Term n) :
    sat ρ (I.Translation.recognized t) ↔ Marked (val ρ t) := by
  let σ : Laver.Arith.Sub 1 n := fun _ => t
  have h : (I.Translation.recognized (.var 0)).sub σ = I.Translation.recognized t := by
    simp only [I.Translation.recognized, Form.ex, Form.sub, instance_sub, A.Outer.lift_sub]
    rfl
  rw [← h, sat_sub]
  unfold Marked
  apply Iff.of_eq
  apply congrArg (fun η => sat η (I.Translation.recognized (.var 0)))
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

theorem ordinary_translation {u v : M} (h : ¬ Marked u)
    (tr : Ordinary u v) : sat (ext u (ext v Fin.elim0)) I.fixedBackend.translate := by
  change sat (ext u (ext v Fin.elim0))
    (I.Translation.select I.Translate.ordinary (.var 0) (.var 1))
  rw [I.Translation.select, sat]
  intro _
  rw [sat_and, binary]
  refine ⟨?_,tr⟩
  rw [sat, marked_iff]
  exact h

theorem ordinary_intro {ρ : Fin 5 → M} {d v : M} (h : ¬ Marked (ρ 1))
    (tr : Ordinary (ρ 1) v) (pr : Accepted d v) : sat ρ result := by
  refine (result_iff ρ).mpr ⟨d,v,?_,pr⟩
  exact ordinary_translation h tr


variable [IsPA M]

/-- No use of the source certificate on the recognized branch.
The index is an arbitrary element of the PA model. -/
theorem fixed_intro (c : UpperInput) (ρ : Fin 5 → M) (h : Marked (ρ 1)) :
    sat ρ result := by
  obtain ⟨k,hk⟩ := (sat_ex ..).mp (show sat (ext (ρ 1) Fin.elim0)
    (.ex (instanceGraph fixed (A.Outer.single (.var 0)) (.var 1))) from h)
  have gen := sound (generator_PA c) (M := M) Fin.elim0
  rw [generated, sat] at gen
  have gen := gen k
  rw [sat_ex] at gen
  obtain ⟨d,hd⟩ := gen
  rw [sat_ex] at hd
  obtain ⟨v,hv⟩ := hd
  rw [sat_and] at hv
  let η := ext v (ext d (ext k Fin.elim0))
  have pr := binary η prfTE (.var 1) (.var 0)
  rw [bin, prfTE_sub] at pr
  refine (result_iff ρ).mpr ⟨d,v,?_,pr.mp hv.2⟩
  let ξ := ext (ρ 1) η
  have empty : SatCtx ξ [] := by simp [SatCtx]
  have emitted : sat ξ (I.emitted c).lift := (sat_lift ..).mpr hv.1
  let σ : Laver.Arith.Sub 2 4 := fun i => Fin.cases (.var 3) (fun _ => .var 0) i
  have eq : (fun i => val ξ (σ i)) = ext k (ext (ρ 1) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
      rfl
  have inst : sat ξ ((instanceGraph fixed (A.Outer.single (.var 0)) (.var 1)).sub σ) := by
    rw [sat_sub, eq]
    exact hk
  rw [instance_sub] at inst
  exact (binary ξ I.fixedBackend.translate (.var 0) (.var 1)).mp
    (soundCtx (I.translateOutput I.Translate.ordinary c) ξ ((empty.cons emitted).cons inst))

theorem close_five {p : Form 5}
    (h : ∀ (D : Type) [Ops D] [IsPA D] (ρ : Fin 5 → D), sat ρ p) : Proof [] p := by
  have pf : PA (.all (.all (.all (.all (.all p))))) := by
    apply completeness
    intro D ops pa b a d u q
    exact h D _
  exact pf.fresh.fresh.fresh.fresh.fresh

theorem fixed_PA (c : UpperInput) :
    Proof [] (.imp (I.Translation.recognized (.var 1)) result) := by
  apply close_five
  intro D ops pa ρ
  rw [sat, marked_iff]
  exact fixed_intro c ρ

end LTF.B.FromTape
