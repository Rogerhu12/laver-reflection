import LTF.A.ArithmeticNum

/-!
# Definable bounded collection in the model

Quantifier ranges can be nonstandard. To obtain a single cutoff working for
every member of such a range, the induction formula quantifies over the
cutoff in the model. No external finiteness of an interval is used.
-/
namespace LTF.A.Model.Cutoff
open Laver.Arith (Term Form)
variable {M : Type} [Ops M] {n k : Nat}

theorem tuple (f : (Fin n → M) → Fin k → M)
    (h : ∀ i, DT (fun e => f e i)) :
    ∃ l : List M, ∀ {m : Nat} (ρ : Fin m → M), Cover l ρ →
      ∃ s : Laver.Arith.Sub k (m+n), ∀ e i, val (join ρ e) (s i) = f e i := by
  induction k with
  | zero => exact ⟨[],fun _ _ => ⟨Fin.elim0,fun _ i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨l,u⟩ := h 0
    obtain ⟨r,v⟩ := ih (fun e i => f e i.succ) (fun i => h i.succ)
    refine ⟨l ++ r,fun ρ hr => ?_⟩
    obtain ⟨t,ht⟩ := u ρ hr.left
    obtain ⟨s,hs⟩ := v ρ hr.right
    refine ⟨Fin.cases t s,fun e i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht e
    · exact hs e j

theorem dp_sat (p : Form k) (f : (Fin n → M) → Fin k → M)
    (h : ∀ i, DT (fun e => f e i)) : DP (fun e => sat (f e) p) := by
  obtain ⟨l,u⟩ := tuple f h
  refine ⟨l,fun ρ hr => ?_⟩
  obtain ⟨s,hs⟩ := u ρ hr
  refine ⟨p.sub s,fun e => ?_⟩
  rw [sat_sub,show (fun i => val (join ρ e) (s i)) = f e from funext (hs e)]

def Large (P : M → Prop) : Prop := ∃ L, ∀ B, lt L B → P B

theorem Large.map {P Q : M → Prop} (a : Large P) (f : ∀ B, P B → Q B) : Large Q := by
  obtain ⟨L,h⟩ := a
  exact ⟨L,fun B hB => f B (h B hB)⟩

theorem Large.bound (x : M) : Large (fun B => lt x B) := ⟨x,fun _ b => b⟩

variable [IsPA M]

theorem split_lt {x y B : M} (h : lt (add x y) B) : lt x B ∧ lt y B :=
  ⟨lt_of_le_of_lt (le_add_right _ _) h,lt_of_le_of_lt (le_add_left _ _) h⟩

theorem Large.both {P Q : M → Prop} (a : Large P) (b : Large Q) :
    Large (fun B => P B ∧ Q B) := by
  obtain ⟨L,h⟩ := a
  obtain ⟨K,g⟩ := b
  exact ⟨add L K,fun B hB => ⟨h B (split_lt hB).1,g B (split_lt hB).2⟩⟩

theorem collect (v : M) (P : M → M → Prop) (d : Definable₂ P)
    (h : ∀ i, Large (P i)) : Large (fun B => ∀ i, lt i v → P i B) := by
  apply induction_on (P:=fun x => Large (fun B => ∀ i, lt i x → P i B)) v
  · unfold Large
    definable
  · exact ⟨num 0,fun _ _ i hi => False.elim (not_lt_zero _ hi)⟩
  · intro x hx
    apply (hx.both (h x)).map
    intro B hB i hi
    rcases lt_succ.mp hi with g|rfl
    · exact hB.1 _ g
    · exact hB.2

end LTF.A.Model.Cutoff
