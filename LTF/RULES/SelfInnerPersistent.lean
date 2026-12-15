import LTF.RULES.SelfInnerExtract

/-! Persistent witnesses are extracted from actual universal leaf
marks. No inversion of the new negative forcing is assumed. -/
namespace LTF.RULES.SelfInner
open Laver.Arith LTF.A.Model LTF.H6
open Choice (Next chart chooseF nextF sat_choose sat_next)
open Diagonal (atom)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choice.Choices M}
  {b k p s h i y e x : M}

def counter (w : Form 4) (h i y e x b : M) :=
  Names.domain x h ∧ chart w i y e x ∧ ∃ v, Next e i x v ∧
    ∃ p s, Mask (names h) (chart w) b p s ∧ Forces p s y v False

def counterAt (w : Form 4) : Form 6 :=
  .and (Names.Code.domF (.var 0) (.var 2))
    (.and (chooseF w (.var 3) (.var 4) (.var 5) (.var 0))
      (.ex (.and (nextF (.var 6) (.var 4) (.var 1) (.var 0))
        (.ex (.ex (.and (maskF w (.var 5) (.var 4) (.var 1) (.var 0))
          (forcesF (.var 1) (.var 0) (.var 7) (.var 2) false)))))))

theorem counterSpec (w : Form 4) (ρ : Fin 6 → M) :
    sat ρ (counterAt w) ↔ counter w (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 0) (ρ 1) := by
  simp only [counterAt,sat_and,sat_ex,Names.Code.sat_dom,sat_choose,sat_next,
    sat_forcesFalse,sat_mask,val]
  <;> rfl

theorem counterDef (w : Form 4) (h i y e : M) : Definable₂ (counter w h i y e) := by
  let σ : (Fin 2 → M) → Fin 6 → M :=
    fun r => ext (r 0) (ext (r 1) (ext h (ext i (ext y (ext e Fin.elim0)))))
  have d : ∀ j, DT (fun r => σ r j) := by
    intro j
    match j with
    | ⟨0,_⟩ => exact dt_var 0
    | ⟨1,_⟩ => exact dt_var 1
    | ⟨2,_⟩ => exact dt_const h
    | ⟨3,_⟩ => exact dt_const i
    | ⟨4,_⟩ => exact dt_const y
    | ⟨5,_⟩ => exact dt_const e
  have eq : (fun r : Fin 2 → M => counter w h i y e (r 0) (r 1)) =
      (fun r => sat (σ r) (counterAt w)) :=
    funext fun r => propext (counterSpec w (σ r)).symm
  unfold Definable₂
  rw [eq]
  exact Cutoff.dp_sat (counterAt w) σ d

theorem Live.counter
    (live : Live (names h) (chart selector) p s) (marked : mark s (atom 4 i y) e) :
    ∃ x, names h x ∧ chart selector i y e x ∧ ∃ v, Next e i x v ∧
      Negative (names h) (chart selector) y v := by
  let limit := Tower.lim (S (S (add e y)))
  have mono : ∀ x b k, le k b → _root_.LTF.RULES.SelfInner.counter selector h i y e x b → _root_.LTF.RULES.SelfInner.counter selector h i y e x k := by
    rintro x b k l ⟨d,t,v,n,p,s,f,a⟩
    exact ⟨d,t,v,n,p,s,weakenBound f l,a⟩
  have allB (b) : ∃ x, lt x limit ∧ _root_.LTF.RULES.SelfInner.counter selector h i y e x b := by
    obtain ⟨u,v,mask,keep⟩ := live b
    have hit := keep.2 (atom 4 i y) e marked
    obtain ⟨x,domain,can,z,next,body⟩ :=
      ((mask _ _ (.inr hit)).2.2 i y rfl).2 hit
    exact ⟨x,((Tower.eligible i y e x).mp can).1,domain,can,z,next,u,v,mask,body⟩
  obtain ⟨x,_,allX⟩ := Choice.persistent (counterDef selector h i y e) mono limit allB
  obtain ⟨domain,can,v,next,_⟩ := allX (num 0)
  refine ⟨x,domain,can,v,next,fun b => ?_⟩
  obtain ⟨_,_,u,other,g⟩ := allX b
  obtain rfl := Choice.nextUnique next other
  exact g

theorem Live.instantiateMark {v : M} (live : Live D W p s)
    (marked : mark p (atom 4 i y) e) (domain : D x) (next : Next e i x v) :
    Positive D W y v := by
  intro b
  obtain ⟨u,z,mask,keep⟩ := live (add b (S x))
  have small : lt x (add b (S x)) :=
    lt_of_lt_of_le (lt_succ_self x) (le_add_left _ _)
  have hit := keep.1 (atom 4 i y) e marked
  obtain ⟨w,other,body⟩ :=
    ((mask _ _ (.inl hit)).2.2 i y rfl).1 hit x (.inl small) domain
  obtain rfl := Choice.nextUnique next other
  exact ⟨u,z,weakenBound mask (le_add_right _ _),body⟩

#print axioms Live.counter
#print axioms Live.instantiateMark
end LTF.RULES.SelfInner
