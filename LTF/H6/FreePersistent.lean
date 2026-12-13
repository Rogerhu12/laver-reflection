import LTF.H6.Persistence
import LTF.H6.FreeTower
import LTF.H6.Coherence

/-! A forced literal determines a leaf decision. Persistent extraction
then only uses the bound on the selector, never a bound on the PA
assignment or a fixed list of quantifier instances. -/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Choice (Next chart chooseF nextF sat_choose sat_next)
open Diagonal (atom)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M] {D : M → Prop} {W : Choice.Choices M}
  {b k p s h i y e x : M}

theorem weakenBound (f : Mask D W b p s) (l : le k b) : Mask D W k p s := by
  intro c v a
  obtain ⟨ctor,atms,bind⟩ := f c v a
  refine ⟨ctor,atms,fun j q eq => ⟨?_,(bind j q eq).2⟩⟩
  intro yes z ok dz
  exact (bind j q eq).1 yes z (ok.imp_left (fun m => lt_of_lt_of_le m l)) dz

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

theorem selectorCounter (no : Negative (names h) (chart selector) (atom 4 i y) e) :
    ∃ x, names h x ∧ chart selector i y e x ∧ ∃ v, Next e i x v ∧
      Negative (names h) (chart selector) y v := by
  let limit := Tower.lim (S (S (add e y)))
  have mono : ∀ x b k, le k b → counter selector h i y e x b → counter selector h i y e x k := by
    rintro x b k l ⟨d,t,v,n,p,s,f,a⟩
    exact ⟨d,t,v,n,p,s,weakenBound f l,a⟩
  have allB (b) : ∃ x, lt x limit ∧ counter selector h i y e x b := by
    obtain ⟨p,s,f,neg⟩ := no b
    have hit := forceNeg f ⟨i,y,.inr (.inr rfl)⟩ neg
    obtain ⟨x,d,t,v,n,a⟩ := ((f _ _ (.inr hit)).2.2 i y rfl).2 hit
    exact ⟨x,((Tower.eligible i y e x).mp t).1,d,t,v,n,p,s,f,a⟩
  obtain ⟨x,_,allX⟩ := Choice.persistent (counterDef selector h i y e) mono limit allB
  obtain ⟨d,t,v,n,_⟩ := allX (num 0)
  refine ⟨x,d,t,v,n,fun b => ?_⟩
  obtain ⟨_,_,u,k,g⟩ := allX b
  obtain rfl := Choice.nextUnique n k
  exact g

theorem positiveInstance {v : M}
    (yes : Positive D W (atom 4 i y) e) (dx : D x) (next : Next e i x v) :
    Positive D W y v := by
  intro b
  obtain ⟨p,s,f,pos⟩ := yes (add b (S x))
  have z : lt x (add b (S x)) := lt_of_lt_of_le (lt_succ_self x) (le_add_left _ _)
  have hit := forcePos f ⟨i,y,.inr (.inr rfl)⟩ pos
  obtain ⟨u,n,a⟩ := ((f _ _ (.inl hit)).2.2 i y rfl).1 hit x (.inl z) dx
  obtain rfl := Choice.nextUnique n next
  exact ⟨p,s,weakenBound f (le_add_right _ _),a⟩

#print axioms selectorCounter
#print axioms positiveInstance
end LTF.H6.Free
