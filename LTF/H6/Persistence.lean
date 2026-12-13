import LTF.H6.Negative
import LTF.H6.Definability

/-! Extraction for a negative universal. Agreement alone does not
fix its witness. Boundedness of the selector and PA induction are
needed to obtain one update answering every challenge. -/
namespace LTF.H6.Choice
open Laver.Arith LTF.A.Model
open Diagonal (atom)
open Tower (names selector)

variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choices M}
  {b k p s h i y e x : M}

theorem weakenBound (f : Mask D W b p s) (l : le k b) : Mask D W k p s := by
  intro c v a
  obtain ⟨ctor,atms,props,bind⟩ := f c v a
  refine ⟨ctor,atms,props,fun j q eq => ⟨?_,(bind j q eq).2⟩⟩
  intro yes z ok dz
  exact (bind j q eq).1 yes z (ok.imp_left (fun m => lt_of_lt_of_le m l)) dz

/-- A definable decreasing family of nonempty subsets of an internally
finite interval has a common point, even if the bound is nonstandard. -/
theorem persistent {P : M → M → Prop} (dp : Definable₂ P)
    (mono : ∀ x b k, le k b → P x b → P x k) (n : M)
    (every : ∀ b, ∃ x, lt x n ∧ P x b) : ∃ x, lt x n ∧ ∀ b, P x b := by
  let A := fun z => (∀ b, ∃ x, lt x z ∧ P x b) → ∃ x, lt x z ∧ ∀ b, P x b
  have da : Definable A := by
    unfold A
    definable
  refine induction_on n da ?_ ?_ every
  · intro ok
    obtain ⟨x,l,_⟩ := ok (num 0)
    exact (not_lt_zero x l).elim
  · intro z ih ok
    by_cases yes : ∀ b, P z b
    · exact ⟨z,lt_succ_self _,yes⟩
    obtain ⟨b,no⟩ := Classical.not_forall.mp yes
    have small (k) : ∃ x, lt x z ∧ P x k := by
      obtain ⟨x,d,p⟩ := ok (add b k)
      rcases lt_succ.mp d with l|rfl
      · exact ⟨x,l,mono _ _ _ (le_add_left _ _) p⟩
      · exact (no (mono _ _ _ (le_add_right _ _) p)).elim
    obtain ⟨x,l,p⟩ := ih small
    exact ⟨x,lt_trans l (lt_succ_self _),p⟩

def counter (w : Form 4) (h i y e x b : M) :=
  Names.domain x h ∧ chart w i y e x ∧ ∃ v, Next e i x v ∧
    ∃ p s, mark p y v ∧ ¬ mark s y v ∧ Mask (names h) (chart w) b p s

/-- Open slots x,b,h,i,y,e in that order. -/
def counterAt (w : Form 4) : Form 6 :=
  .and (Names.Code.domF (.var 0) (.var 2))
    (.and (chooseF w (.var 3) (.var 4) (.var 5) (.var 0))
      (.ex (.and (nextF (.var 6) (.var 4) (.var 1) (.var 0))
        (.ex (.ex (.and (bitF (.var 1) (.var 7) (.var 2))
          (.and (.neg (bitF (.var 0) (.var 7) (.var 2)))
            (maskF w (.var 5) (.var 4) (.var 1) (.var 0)))))))))

theorem counterSpec (w : Form 4) (ρ : Fin 6 → M) :
    sat ρ (counterAt w) ↔ counter w (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 0) (ρ 1) := by
  simp only [counterAt,sat_and,sat_ex,Names.Code.sat_dom,sat_choose,sat_next,
    sat_bitF,sat,sat_mask,val]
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

theorem extract {w : Form 4} (limit : M) (small : ∀ x, chart w i y e x → lt x limit)
    (no : Negative (names h) (chart w) (atom 4 i y) e) :
    ∃ x, names h x ∧ chart w i y e x ∧ ∃ v, Next e i x v ∧
      Negative (names h) (chart w) y v := by
  have mono : ∀ x b k, le k b → counter w h i y e x b → counter w h i y e x k := by
    rintro x b k l ⟨d,t,v,n,p,s,a,r,f⟩
    exact ⟨d,t,v,n,p,s,a,r,weakenBound f l⟩
  have allB (b) : ∃ x, lt x limit ∧ counter w h i y e x b := by
    obtain ⟨p,s,hit,neg,f⟩ := no b
    obtain ⟨x,d,t,v,n,a,r⟩ := ((f _ _ hit).2.2.2 i y rfl).2 neg
    exact ⟨x,small x t,d,t,v,n,p,s,a,r,f⟩
  obtain ⟨x,_,allX⟩ := persistent (counterDef w h i y e) mono limit allB
  obtain ⟨d,t,v,n,_⟩ := allX (num 0)
  refine ⟨x,d,t,v,n,fun b => ?_⟩
  obtain ⟨_,_,u,k,g⟩ := allX b
  obtain rfl := nextUnique n k
  exact g

theorem positiveInstance {v : M}
    (yes : Positive D W (atom 4 i y) e) (dx : D x) (next : Next e i x v) :
    Positive D W y v := by
  intro b
  obtain ⟨p,s,hit,pos,f⟩ := yes (add b (S x))
  have z : lt x (add b (S x)) := lt_of_lt_of_le (lt_succ_self x) (le_add_left _ _)
  obtain ⟨u,n,a,r⟩ := ((f _ _ hit).2.2.2 i y rfl).1 pos x (.inl z) dx
  obtain rfl := nextUnique n next
  exact ⟨p,s,a,r,weakenBound f (le_add_right _ _)⟩

theorem selectorCounter (no : Negative (names h) (chart selector) (atom 4 i y) e) :
    ∃ x, names h x ∧ chart selector i y e x ∧ ∃ v, Next e i x v ∧
      Negative (names h) (chart selector) y v :=
  extract _ (fun x t => ((Tower.eligible i y e x).mp t).1) no

#print axioms persistent
#print axioms selectorCounter
#print axioms positiveInstance
end LTF.H6.Choice
