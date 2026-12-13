import LTF.LA34.Agreement
import LTF.A.DefTerm

/-! First-order formation tables. The constructors may be applied at
nonstandard codes. No decoding to a Lean formula is used for inversion. -/
namespace LTF.LA34
open LTF.A.Model
variable {M : Type} [Ops M]

private theorem node_iff (w z : M) : Node (bit w) z ↔
    (∃ i j, z = binaryCode 0 i j) ∨ (∃ i j, z = binaryCode 1 i j) ∨
    (∃ x, z = negCode x ∧ bit w x) ∨
    (∃ x y, z = binaryCode 3 x y ∧ bit w x ∧ bit w y) ∨
    (∃ i y, z = binaryCode 4 i y ∧ bit w y) := by
  constructor
  · intro h
    cases h with
    | eq i j => exact .inl ⟨i,j,rfl⟩
    | mem i j => exact .inr (.inl ⟨i,j,rfl⟩)
    | neg x hx => exact .inr (.inr (.inl ⟨x,rfl,hx⟩))
    | imp x y hx hy => exact .inr (.inr (.inr (.inl ⟨x,y,rfl,hx,hy⟩)))
    | all i y hy => exact .inr (.inr (.inr (.inr ⟨i,y,rfl,hy⟩)))
  · rintro (⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨x,rfl,hx⟩|⟨x,y,rfl,hx,hy⟩|⟨i,y,rfl,hy⟩)
    · exact .eq i j
    · exact .mem i j
    · exact .neg x hx
    · exact .imp x y hx hy
    · exact .all i y hy

set_option maxHeartbeats 1000000 in
theorem formedDef : Definable (Formed (M := M)) := by
  unfold Definable Formed
  simp only [node_iff]
  unfold binaryCode negCode
  repeat' first
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

variable [IsPA M]

private theorem descend {P Q : M → Prop} {z : M}
    (n : Node P z) (f : ∀ x, lt x z → P x → Q x) : Node Q z := by
  cases n with
  | eq i j => exact .eq i j
  | mem i j => exact .mem i j
  | neg x hx => exact .neg x (f x (negSmall x) hx)
  | imp x y hx hy =>
    exact .imp x y (f x (leftSmall 3 x y) hx) (f y (rightSmall 3 x y) hy)
  | all i y hy => exact .all i y (f y (rightSmall 4 i y) hy)

theorem Formed.node {z : M} (h : Formed z) : Node Formed z := by
  obtain ⟨w,hz,tree⟩ := h
  exact descend (tree z hz) (fun x _ hx => ⟨w,hx,tree⟩)

theorem Formed.intro {z : M} (h : Node Formed z) : Formed z := by
  have hd : Definable (fun c => lt c (S z) ∧ (c = z ∨ Formed c)) :=
    dp_and (dp_lt (dt_var 0) (dt_const (S z)))
      (dp_or (dp_eq (dt_var 0) (dt_const z)) (app₁ formedDef (dt_var 0)))
  obtain ⟨w,put,get⟩ := B.HeadCheck.table hd (S z)
  refine ⟨w,put z (lt_succ_self z) ⟨lt_succ_self z,.inl rfl⟩,?_⟩
  intro c hc
  obtain ⟨small,ok⟩ := get c hc
  have n : Node Formed c := ok.elim (fun e => e.symm ▸ h) Formed.node
  apply descend n
  intro x hx fx
  have lx := lt_trans hx small
  exact put x lx ⟨lx,.inr fx⟩

theorem Formed.neg {x : M} (hx : Formed x) : Formed (negCode x) :=
  Formed.intro (.neg x hx)

theorem Formed.imp {x y : M} (hx : Formed x) (hy : Formed y) :
    Formed (binaryCode 3 x y) := Formed.intro (.imp x y hx hy)

theorem Formed.all (i : M) {y : M} (hy : Formed y) :
    Formed (binaryCode 4 i y) := Formed.intro (.all i y hy)

theorem Formed.split {x y : M} (h : Formed (binaryCode 3 x y)) :
    Formed x ∧ Formed y := by
  have n := h.node
  generalize e : binaryCode 3 x y = c at n
  cases n with
  | imp i j hi hj =>
    have q := pair_inj (pair_inj e).2
    exact ⟨q.1.symm ▸ hi,(pair_inj q.2).1.symm ▸ hj⟩
  | _ => have := num_inj.mp (pair_inj e).1; contradiction

theorem formedNum (f : B.Fm) : Formed (num f.code : M) := by
  induction f with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Formed.intro (.eq (num i) (num j))
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Formed.intro (.mem (num i) (num j))
  | neg a ha =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact ha.neg
  | imp a b ha hb =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact ha.imp hb
  | all i a ha =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact Formed.all (num i) ha

#print axioms formedNum
#print axioms Formed.split
end LTF.LA34
