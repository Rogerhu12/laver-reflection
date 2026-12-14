import LTF.E.ActionLaws
import LTF.E.PAOrbit

/-! A cyclic operation recovered from the checked table digits in
an arbitrary model of PA. The output of each lookup is unique. -/
namespace LTF.E.Coded.PAQuery
open LTF.A.Model
open Laver.Arith (Term Form BForm validF smallF firstF distribF)
open LTF.D.Internal (two)

variable {R : Type} [Ops R] {s M : R} {n : Nat}

structure Table (s M : R) where
  star : R → R → R
  star_def : ∀ {q p : R}, lt q (pow (num 2) s) → lt p (pow (num 2) s) →
    ∀ z, Entry s M q p z ↔ star q p = z
  star_lt : ∀ q p, lt (star q p) (pow (num 2) s)
  ld : ∀ a b c, star a (star b c) = star (star a b) (star a c)
  step : ∀ a b, star a (S b) = star (star a b) (S a)
  zero : ∀ a, star a (num 0) = num 0
  period : ∀ a, star a (pow (num 2) s) = num 0
  first : ∀ {a}, lt (S a) (pow (num 2) s) → star a (num 1) = S a
  last : ∀ {a}, S a = pow (num 2) s → star a (num 1) = num 0
  rise : ∀ {a}, lt a (pow (num 2) s) → ∀ b, star a b = num 0 ∨ lt a (star a b)
  defrow : ∀ a, Definable₂ (fun i u => star a i = u)
  unit : ∀ {a}, lt a (pow (num 2) s) → star (num 0) a = a
  norm : ∀ a, ∃ b, lt b (pow (num 2) s) ∧ ∀ i, star a i = star b i
  left : ∀ a b, star (add a (pow (num 2) s)) b = star a b

namespace Checked
def Rem (D i x : R) := lt x D ∧ ∃ q, i = add x (mul D q)

structure Spec (s M : R) : Prop where
  large : lt (num 1) (pow (num 2) s)
  small : ∀ a, lt a (pow (num 2) s) → ∀ b, lt b (pow (num 2) s) →
    ∃ x, lt x (pow (num 2) s) ∧ Entry s M a b x
  start : ∀ a, lt a (pow (num 2) s) →
    (lt (S a) (pow (num 2) s) → Entry s M a (num 1) (S a)) ∧
    (S a = pow (num 2) s → Entry s M a (num 1) (num 0))
  dist : ∀ a, lt a (pow (num 2) s) → ∀ b, lt b (pow (num 2) s) →
    ∀ c, lt c (pow (num 2) s) →
    ∃ x, lt x (pow (num 2) s) ∧ ∃ y, lt y (pow (num 2) s) ∧
    ∃ z, lt z (pow (num 2) s) ∧ ∃ w, lt w (pow (num 2) s) ∧
    Entry s M b c x ∧ Entry s M a b y ∧ Entry s M a c z ∧
    Entry s M a x w ∧ Entry s M y z w

private theorem cell_graph (ρ : Fin n → R) (d b i j x : Term n) :
    sat ρ (Laver.Arith.cellF d b i j x).toForm ↔
      Digit (S (val ρ d)) (val ρ b) (add (val ρ j) (mul (val ρ d) (val ρ i))) (val ρ x) :=
  sat_read ρ (Laver.Arith.next d) b (.add j (.mul d i)) x

theorem sat_cert (ρ : Fin n → R) (a b : Term n)
    (large : lt (num 1) (pow (num 2) (val ρ a)))
    (valid : sat ρ (validF (two a) b).toForm) : Spec (val ρ a) (val ρ b) := by
  change sat ρ (Form.and (smallF (two a) b).toForm
    (.and (firstF (two a) b).toForm (distribF (two a) b).toForm)) at valid
  rw [sat_and,sat_and] at valid
  refine ⟨large,?_,?_,?_⟩
  · have e := valid.1
    simp only [smallF,BForm.toForm,sat,sat_and,sat_ex,cell_graph,val_lift,val] at e
    exact e
  · have e := valid.2.1
    simp only [firstF,BForm.toForm,sat,sat_and,cell_graph,val_lift,val] at e
    exact e
  · have e := valid.2.2
    simp only [distribF,BForm.toForm,sat,sat_and,sat_ex,cell_graph,val_lift,val] at e
    exact e

variable [IsPA R] {D i x y : R}

theorem Rem.small (h : lt i D) : Rem D i i := ⟨h,num 0,by rw [mul_zero,add_zero]⟩

theorem Rem.shift (h : Rem D i x) : Rem D (add i D) x := by
  obtain ⟨hx,q,rfl⟩ := h
  exact ⟨hx,S q,by rw [mul_succ,add_assoc]⟩

theorem Rem.next (h : Rem D i x) (hs : lt (S x) D) : Rem D (S i) (S x) := by
  obtain ⟨_,q,rfl⟩ := h
  exact ⟨hs,q,(succ_add ..).symm⟩

theorem Rem.wrap (h : Rem D i x) (hs : S x = D) : Rem D (S i) (num 0) := by
  obtain ⟨_,q,rfl⟩ := h
  refine ⟨hs ▸ zero_lt_succ x,S q,?_⟩
  rw [← succ_add,hs,mul_succ,zero_add,add_comm]

theorem remainder (hd : lt (num 0) D) (i : R) : ∃ x, Rem D i x := by
  obtain ⟨u,x,h,e⟩ := divide i D hd
  exact ⟨x,h,u,e⟩

theorem Rem.unique (h : Rem D i x) (g : Rem D i y) : x = y := by
  obtain ⟨hx,q,e⟩ := h
  obtain ⟨hy,t,f⟩ := g
  exact (split_unique hx hy (e.symm.trans f)).1

namespace Spec
variable (t : Spec s M)
include t

theorem pos : lt (num 0) (pow (num 2) s) := lt_trans zero_lt_one t.large

noncomputable def res (t : Spec s M) (a : R) : R :=
  Classical.choose (remainder t.pos a)

theorem rem (a : R) : Rem (pow (num 2) s) a (t.res a) :=
  Classical.choose_spec (remainder t.pos a)

theorem small_res {a : R} (ha : lt a (pow (num 2) s)) : t.res a = a :=
  (t.rem a).unique (Rem.small ha)

theorem repeat_res (a : R) : t.res (add a (pow (num 2) s)) = t.res a :=
  (t.rem _).unique (t.rem a).shift

noncomputable def op (t : Spec s M) (a b : R) :=
  Classical.choose (t.small _ (t.rem a).1 _ (t.rem b).1)

theorem lookup_op (a b : R) :
    lt (t.op a b) (pow (num 2) s) ∧ Entry s M (t.res a) (t.res b) (t.op a b) :=
  Classical.choose_spec (t.small _ (t.rem a).1 _ (t.rem b).1)

theorem entry {a b : R} (ha : lt a (pow (num 2) s)) (hb : lt b (pow (num 2) s))
    (z : R) : Entry s M a b z ↔ t.op a b = z := by
  have e := (t.lookup_op a b).2
  rw [t.small_res ha,t.small_res hb] at e
  exact ⟨fun k => Digit.unique e k,fun k => k ▸ e⟩

theorem norm (a b : R) : t.op (t.res a) (t.res b) = t.op a b :=
  (t.entry (t.rem a).1 (t.rem b).1 _).mp (t.lookup_op a b).2

theorem ld (a b c : R) : t.op a (t.op b c) = t.op (t.op a b) (t.op a c) := by
  obtain ⟨x,hx,y,hy,z,hz,w,_,e,f,g,j,k⟩ := t.dist _ (t.rem a).1 _ (t.rem b).1 _ (t.rem c).1
  have h₁ := Digit.unique (t.lookup_op b c).2 e
  have h₂ := Digit.unique (t.lookup_op a b).2 f
  have h₃ := Digit.unique (t.lookup_op a c).2 g
  have h₄ := (t.entry (t.rem a).1 hx w).mp j
  have h₅ := (t.entry hy hz w).mp k
  rw [h₁,h₂,h₃,← t.norm a x,t.small_res hx,h₄,h₅]

theorem one (a : R) : t.op a (num 1) = t.res (S a) := by
  have h := t.rem a
  have e := (t.lookup_op a (num 1)).2
  rw [t.small_res t.large] at e
  rcases succ_le_of_lt h.1 with u|u
  · exact (Digit.unique e ((t.start _ h.1).1 u)).trans ((h.next u).unique (t.rem _))
  · exact (Digit.unique e ((t.start _ h.1).2 u)).trans ((h.wrap u).unique (t.rem _))

theorem op_congr {a b c d : R} (h : t.res a = t.res c) (k : t.res b = t.res d) :
    t.op a b = t.op c d := by
  rw [← t.norm a b,h,k,t.norm]

theorem step (a b : R) : t.op a (S b) = t.op (t.op a b) (S a) := by
  have red (x y : R) : t.op x (S y) = t.op x (t.op y (num 1)) := by
    rw [t.one]
    exact t.op_congr rfl (t.small_res (t.rem _).1).symm
  rw [red a b,t.ld,← red]

theorem op_row (a i u : R) :
    t.op a i = u ↔ ∃ j, Rem (pow (num 2) s) i j ∧ Entry s M (t.res a) j u := by
  constructor
  · rintro rfl
    exact ⟨_,t.rem i,(t.lookup_op a i).2⟩
  · rintro ⟨j,h,e⟩
    rw [h.unique (t.rem i)] at e
    exact Digit.unique (t.lookup_op a i).2 e

theorem defrow (a : R) : Definable₂ (fun i u => t.op a i = u) := by
  simp only [t.op_row]
  unfold Definable₂ Rem
  apply dp_ex
  apply dp_and
  · definable
  · apply dpEntry <;> definable

theorem unit_pos (i : R) : t.op (num 0) (S i) = t.res (S i) := by
  let d := pow (num 2 : R) s
  let P (j : R) := ∃ u, t.op (num 0) (S j) = u ∧ Rem d (S j) u
  have df : Definable P := by
    unfold Definable P Rem S
    apply dp_ex
    apply dp_and
    · exact app₂ (R := fun j u => t.op (num 0) j = u)
        (f := fun σ : Fin 2 → R => add (σ 1) (num 1)) (g := fun σ => σ 0)
        (t.defrow (num 0)) (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0)
    · definable
  have eq {j : R} (h : P j) : t.op (num 0) (S j) = t.res (S j) := by
    obtain ⟨u,e,r⟩ := h
    exact e.trans (r.unique (t.rem _))
  apply eq
  apply induction_on i df
  · refine ⟨_,?_,t.rem (S (num 0))⟩
    exact (congrArg (t.op (num 0)) (numeral 0).symm).trans (t.one (num 0))
  · intro j h
    refine ⟨_,?_,t.rem (S (S j))⟩
    rw [t.step,eq h,← numeral 0,t.one]
    have r := t.rem (S j)
    rcases succ_le_of_lt r.1 with u|u
    · exact (t.small_res u).trans ((r.next u).unique (t.rem _))
    · exact ((Rem.wrap (Rem.small r.1) u).unique (t.rem _)).symm.trans
        ((r.wrap u).unique (t.rem _))

theorem op_period (a : R) : t.op a (pow (num 2) s) = t.op a (num 0) := by
  have h := t.repeat_res (num 0)
  rw [zero_add] at h
  exact t.op_congr rfl h

theorem unit_all (i : R) : t.op (num 0) i = t.res i := by
  rcases zero_or_succ i with h|⟨j,rfl⟩
  · rw [h,← t.op_period]
    have e := t.repeat_res (num 0)
    rw [zero_add] at e
    rw [← e]
    obtain ⟨j,hj⟩ := pos_is_succ t.pos
    rw [hj]
    exact t.unit_pos j
  · exact t.unit_pos j

theorem unit {i : R} (h : lt i (pow (num 2) s)) : t.op (num 0) i = i :=
  (t.unit_all i).trans (t.small_res h)

theorem first {a : R} (h : lt (S a) (pow (num 2) s)) : t.op a (num 1) = S a :=
  (t.one a).trans (t.small_res h)

theorem last {a : R} (h : S a = pow (num 2) s) : t.op a (num 1) = num 0 := by
  have e := t.repeat_res (num 0)
  rw [zero_add] at e
  rw [t.one,h,e,t.small_res t.pos]

private theorem start_rise {a : R} (ha : lt a (pow (num 2) s)) :
    t.op a (num 1) = num 0 ∨ lt a (t.op a (num 1)) := by
  rcases succ_le_of_lt ha with h|h
  · exact .inr (by rw [t.first h]; exact lt_succ_self a)
  · exact .inl (t.last h)

private theorem row_rise {a : R} (ha : lt a (pow (num 2) s))
    (ih : ∀ u, lt u (pow (num 2) s) → lt a u → ∀ i,
      t.op u (S i) = num 0 ∨ lt u (t.op u (S i))) (i : R) :
    t.op a (S i) = num 0 ∨ lt a (t.op a (S i)) := by
  let P (i : R) := ∀ v, t.op a (S i) = v → v = num 0 ∨ lt a v
  have df : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_imp
    · exact app₂ (R := fun j u => t.op a j = u)
        (f := fun σ : Fin 2 → R => add (σ 1) (num 1)) (g := fun σ => σ 0)
        (t.defrow a) (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0)
    · definable
  suffices h : P i from h _ rfl
  apply induction_on i df
  · rintro v rfl
    rw [← numeral 0]
    exact t.start_rise ha
  · rintro j h v rfl
    rw [t.step a (S j)]
    rcases h _ rfl with z|gt
    · rw [z,t.unit_all,← t.one]
      exact t.start_rise ha
    · exact (ih _ (t.lookup_op _ _).1 gt a).imp_right (lt_trans gt)

private theorem all_rise (k : R) :
    ∀ a, lt a (pow (num 2) s) → le (pow (num 2) s) (add a k) →
      ∀ i, t.op a (S i) = num 0 ∨ lt a (t.op a (S i)) := by
  let D := pow (num 2 : R) s
  let P (j : R) := ∀ a, lt a D → le D (add a j) → ∀ i b v,
    Rem D (S i) b → Entry s M a b v → v = num 0 ∨ lt a v
  have df : Definable P := by
    unfold P le Rem S
    definable
    all_goals first | (apply dpEntry <;> definable) | (unfold Entry Digit; definable)
  have go (j : R) (h : P j) (a : R) (ha : lt a D) (aj : le D (add a j)) (i : R) :
      t.op a (S i) = num 0 ∨ lt a (t.op a (S i)) := by
    have e := (t.lookup_op a (S i)).2
    rw [t.small_res ha] at e
    exact h a ha aj i _ _ (t.rem _) e
  suffices h : P k from go k h
  apply induction_on k df
  · intro a ha hn
    rw [add_zero] at hn
    exact (not_lt_of_le hn ha).elim
  · intro j h a ha aj i b v remB hit
    have hv : t.op a (S i) = v := (t.op_row ..).mpr
      ⟨b,remB,by rw [t.small_res ha]; exact hit⟩
    rw [← hv]
    apply t.row_rise ha
    intro u hu au
    rw [add_succ,← succ_add] at aj
    exact go j h u hu (le_trans aj (add_le_add_right (succ_le_of_lt au) j))

theorem rise {a : R} (ha : lt a (pow (num 2) s)) (b : R) :
    t.op a b = num 0 ∨ lt a (t.op a b) := by
  have e := t.all_rise (pow (num 2) s) a ha (le_add_left ..)
  rcases zero_or_succ b with h|⟨i,rfl⟩
  · rw [h,← t.op_period]
    obtain ⟨i,u⟩ := pos_is_succ t.pos
    rw [u]
    exact e i
  · exact e i

theorem zero (a : R) : t.op a (num 0) = num 0 := by
  have h := t.ld a (num 0) (num 0)
  rw [t.unit t.pos] at h
  have j := t.rise (t.lookup_op a (num 0)).1 (t.op a (num 0))
  rwa [← h, or_iff_left (lt_irrefl _)] at j

noncomputable def table (t : Spec s M) : Table s M where
  star := t.op
  star_def := t.entry
  star_lt := fun a b => (t.lookup_op a b).1
  ld := t.ld
  step := t.step
  zero := t.zero
  period := fun a => (t.op_period a).trans (t.zero a)
  first := t.first
  last := t.last
  rise := t.rise
  defrow := t.defrow
  unit := t.unit
  norm := fun a => ⟨t.res a,(t.rem a).1,fun i =>
    t.op_congr (t.small_res (t.rem a).1).symm rfl⟩
  left := fun a _ => t.op_congr (t.repeat_res a) rfl

end Spec
end Checked
end LTF.E.Coded.PAQuery
