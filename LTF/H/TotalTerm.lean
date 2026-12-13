import LTF.H.Recognize
import LTF.H.Length
import LTF.A.HoldsComplete

/-! # Existence of term values at arbitrary internal arities

The universal test in the formation predicate can be instantiated with
pairs of syntax and arity for which evaluation is total. All sufficiently
large squares then compute the same value for a given assignment. -/

namespace LTF.H.Total
open LTF.A.Model hiding Closed
open LTF.A.Model.Cutoff

variable {M : Type} [Ops M] [IsPA M] {x y c a l i : M}

/-- A drop of length l certifies a read at every earlier position. -/
theorem gets_of_lt {t : M} (d : Drops a l t) (hi : lt i l) : ∃ v, Gets a i v := by
  have hd := drops_def a
  have hg := gets_def a
  let P := fun j => ∀ b, Drops a j b → ∀ z, lt z j → ∃ v, Gets a z v
  suffices h : P l from h t d i hi
  apply induction_on l (show Definable P from by unfold P; definable)
  · exact fun _ _ z hz => False.elim (not_lt_zero z hz)
  · intro j ih b hb z hz
    obtain ⟨v,_,_,h,_,dv⟩ := drops_pair.mp hb
    rcases lt_succ.mp hz with hz | rfl
    · exact ih _ dv _ hz
    · exact ⟨v,b,h,dv⟩

def Eval (c a : M) := ∃ v, Large (fun B => TB B c a v)

def TermOK (c l : M) := ∀ a, Drops a l (num 0) → Eval c a

theorem term_def : Definable₂ (TermOK (M := M)) := by
  unfold Definable₂ TermOK Eval Large
  repeat' first
    | apply dp_drops | apply dp_tb
    | apply dt_var | apply dt_const | apply dp_all | apply dp_imp
    | apply dp_lt | apply dp_ex

private theorem leaf {v : M} (st : ∀ R, TStep R a c v x x x x) : Eval c a := by
  refine ⟨v, ?_⟩
  apply (((Large.bound c).both (Large.bound v)).both (Large.bound x)).map
  rintro B ⟨⟨hc,hv⟩,hx⟩
  exact tb_step hc hv hx hx hx hx (st _)

private theorem join (hx : Eval x a) (hy : Eval y a) (f : M → M → M)
    (st : ∀ v w, ∀ R : M → M → Prop, R x v → R y w → TStep R a c (f v w) x y v w) :
    Eval c a := by
  obtain ⟨v,t⟩ := hx
  obtain ⟨w,r⟩ := hy
  refine ⟨f v w, ?_⟩
  apply (((Large.bound c).both (Large.bound (f v w))).both (t.both r)).map
  rintro B ⟨⟨hc,hv⟩,tx,ty⟩
  exact tb_step hc hv tx.1 ty.1 tx.2.1 ty.2.1 (st v w _ tx ty)

theorem term_step {s : M}
    (get : ∀ z, lt z c → mark s z l → TermOK z l)
    (hx : lt x c) (hy : lt y c) (st : TermStep s c l x y) : TermOK c l := by
  intro a ha
  rcases st with rfl | ⟨hi,rfl⟩ | ⟨mx,st⟩
  · exact leaf (v := num 0) (x := num 0) fun _ => .inl ⟨rfl,rfl⟩
  · obtain ⟨v,hv⟩ := gets_of_lt ha hi
    exact leaf (v := v) (x := x) fun _ => .inr (.inl ⟨rfl,hv⟩)
  · have tx := get _ hx mx a ha
    rcases st with rfl | ⟨my,st⟩
    · exact join tx tx (fun v _ => S v)
        fun _ _ _ t _ => .inr (.inr ⟨t,.inl ⟨rfl,rfl⟩⟩)
    have ty := get _ hy my a ha
    rcases st with rfl | rfl | rfl
    · exact join tx ty add
        fun _ _ _ t r => .inr (.inr ⟨t,.inr ⟨r,.inl ⟨rfl,rfl⟩⟩⟩)
    · exact join tx ty mul
        fun _ _ _ t r => .inr (.inr ⟨t,.inr ⟨r,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)
    · exact join tx ty pow
        fun _ _ _ t r => .inr (.inr ⟨t,.inr ⟨r,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)

end LTF.H.Total
