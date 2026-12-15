import LTF.TOP3.NameImage
import LTF.A.DefTerm

/-! T3-R. Moving an arbitrary name across an order map of the
bounded ordinal blocks. There is no standardness assumption on
the depth of the set, or on the number of its elements. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}
variable {R U V : M → M → Prop}

variable [IsPA M]

private theorem image (f : Faithful R) (na : normal a) (l : lt m d)
    (ih : ∀ x, bit a x → ∃ y, Move R x y ∧ Depth v m y) :
    ∃ z, Move R (bag a) z ∧ Depth v d z := by
  let P := fun y => ∃ x, bit a x ∧ Move R x y
  have dm := moveDef f.defin
  have dp : Definable P := by
    unfold P Definable
    exact dp_ex (dp_and (dp_bit (dt_const a) (dt_var 0))
      (app₂ dm (dt_var 0) (dt_var 1)))
  have good : ∀ y, P y → Depth v m y := by
    rintro y ⟨x,h,t⟩
    obtain ⟨z,e,q⟩ := ih x h
    rw [single f.defin f.single _ _ _ t e]
    exact q
  obtain ⟨b,hb⟩ := depthBound v m
  obtain ⟨r,p,tight⟩ := code_of dp b (fun y h => hb _ (good y h))
  have h : Matches (Move R) a r := by
    refine ⟨?_,fun y => (p y).mp⟩
    intro x k
    obtain ⟨y,e,_⟩ := ih x k
    exact ⟨y,(p y).mpr ⟨x,k,e⟩,e⟩
  have nr := normalImage f na h tight
  exact ⟨bag r,bagMove f.defin na nr h,bagDepth l nr fun y g => good y ((p y).mp g)⟩

theorem moveTotal (f : Faithful R) (l : le u v)
    (ordinals : ∀ i, lt i u → ∃ j, R i j ∧ lt j v)
    (p : Depth u d x) : ∃ y, Move R x y ∧ Depth v d y := by
  let P := fun n => ∀ x, Depth u n x → ∃ y, Move R x y ∧ Depth v n y
  have du := depthDef u
  have dv := depthDef v
  have dm := moveDef f.defin
  have dp : Definable P := by
    unfold P Definable
    exact dp_all (dp_imp (app₂ du (dt_var 1) (dt_var 0))
      (dp_ex (dp_and (app₂ dm (dt_var 1) (dt_var 0))
        (app₂ dv (dt_var 2) (dt_var 0)))))
  have t : P d := by
    apply strong_induction_on d dp
    intro n ih x h
    rcases h.view with ⟨i,k,rfl,a,b⟩|⟨m,s,rfl,e,q,g⟩
    · obtain ⟨j,t,c⟩ := ordinals _ a
      exact ⟨_,ordMove t k,ordFits n c (b.mono l)⟩
    exact image f q e (fun x t => ih m e x (g x t))
  exact t x p

theorem moveFixed (dr : Definable₂ R) (ordinals : ∀ i, lt i u → R i i)
    (p : Depth u d x) : Move R x x := by
  let P := fun n => ∀ x, Depth u n x → Move R x x
  have du := depthDef u
  have dm := moveDef dr
  have dp : Definable P := by
    unfold P Definable
    exact dp_all (dp_imp (app₂ du (dt_var 1) (dt_var 0))
      (app₂ dm (dt_var 0) (dt_var 0)))
  have t : P d := by
    apply strong_induction_on d dp
    intro n ih x h
    rcases h.view with ⟨i,k,rfl,a,_⟩|⟨m,s,rfl,e,q,g⟩
    · exact ordMove (ordinals _ a) k
    have f : ∀ x, bit s x → ∃ y, bit s y ∧ Move R x y :=
      fun x b => ⟨x,b,ih m e x (g x b)⟩
    exact bagMove dr q q ⟨f,fun x b => ⟨x,b,ih m e x (g x b)⟩⟩
  exact t x p

#print axioms moveTotal
#print axioms moveFixed
end LTF.TOP3.Command.Names
