import LTF.A.HoldsCollection
import LTF.A.TermValue

/-!
# Forcing bounded truth in every sufficiently large square

Closure supplies a known value with the prescribed truth bit. The cutoff
for a quantifier must serve every child valuation, including the endpoint
used by the checking rule. It is chosen by definable collection inside the
model, even when its range is nonstandard.
-/

namespace LTF.A.Model

namespace Cutoff
variable {M : Type} [Ops M] {n : Nat}

def Force (c a : M) (P : Prop) (B : M) :=
  lt c B ∧ lt a B ∧ ∀ s u, Closed B s u → Value s u c a P

theorem dp_false : DP (n:=n) (M:=M) (fun _ => False) := by
  refine ⟨[],fun _ _ => ⟨.neg (.eq (.num 0) (.num 0)),fun _ => ?_⟩⟩
  exact ⟨fun h => h rfl,False.elim⟩

set_option maxHeartbeats 1200000 in
theorem dp_closed {m : Nat} {B s u : (Fin m → M) → M}
    (b : DT B) (a : DT s) (d : DT u) :
    DP (fun e => Closed (B e) (s e) (u e)) := by
  obtain ⟨lb,fb⟩ := b
  obtain ⟨ls,fs⟩ := a
  obtain ⟨lu,fu⟩ := d
  have base : DP (n:=3) (M:=M) (fun e => Closed (e 0) (e 1) (e 2)) := by
    unfold Closed Atomic Binary Binder Rule Value node S
    repeat' first
      | apply dp_tb
      | apply dp_mark
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dt_add
      | apply dp_eq
      | apply dp_lt
      | apply dp_and
      | apply dp_iff
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
      | apply dp_false
  obtain ⟨l,f⟩ := base
  refine ⟨l ++ (lb ++ (ls ++ lu)),fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := f ρ h.left
  obtain ⟨t,ht⟩ := fb ρ h.right.left
  obtain ⟨v,hv⟩ := fs ρ h.right.right.left
  obtain ⟨w,hw⟩ := fu ρ h.right.right.right
  let σ : Laver.Arith.Sub (_+3) (_+m) := Fin.cases t (fun i =>
    Fin.cases v (fun j => Fin.cases w (fun r => .var (param m r)) j) i)
  refine ⟨p.sub σ,fun e => ?_⟩
  rw [sat_sub]
  have eq : (fun i => val (join ρ e) (σ i)) = ext (B e) (ext (s e) (ext (u e) ρ)) := by
    funext i
    refine Fin.cases (ht e) (fun j => ?_) i
    refine Fin.cases (hv e) (fun r => ?_) j
    refine Fin.cases (hw e) (fun q => ?_) r
    exact join_param ρ e q
  rw [eq]
  exact hp (ext (B e) (ext (s e) (fun _ => u e)))

theorem dp_force (e : Fin n → M) (p : Bd (n+1)) :
    Definable₂ (fun i => Force (num p.code) (pair i (pack e)) (bv (ext i e) p)) := by
  have ev : Definable (fun x => bv (ext x e) p) := by
    apply dp_sat p.toFm.out (fun η => ext (η 0) e)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var _
    · exact dt_const _
  unfold Definable₂ Force Value
  repeat' first
    | apply dp_closed
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dp_lt
    | apply dp_and
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | (apply app₁ ev; apply dt_var)


variable [IsPA M]

theorem large_term (e : Fin n → M) (t : Tm n) :
    Large (fun B => TB B (num t.code) (pack e) (tv e t)) := by
  obtain ⟨L,hL⟩ := term_complete e t
  exact ⟨L,fun _ hB => tb_mono hL (le_of_lt hB)⟩

theorem atom {c : M} {P : Prop} (e : Fin n → M) (t r : Tm n)
    (st : ∀ B s u, TB B (num t.code) (pack e) (tv e t) →
      TB B (num r.code) (pack e) (tv e r) →
      Atomic B s u (pack e) (num t.code) (num r.code) → Rule B s u c (pack e) P) :
    Large (Force c (pack e) P) := by
  apply (((Large.bound c).both (Large.bound (pack e))).both
    ((large_term e t).both (large_term e r))).map
  rintro B ⟨⟨hc,ha⟩,ht,hr⟩
  refine ⟨hc,ha,fun s u cl => ?_⟩
  exact st B s u ht hr ((cl _ ha).2 _ ht.1 _ hr.1).1 hc

theorem binary {a c x y : M} {P Q R : Prop}
    (l : Large (Force x a P)) (r : Large (Force y a Q))
    (st : ∀ B s u, Binary B s u a x y → Value s u x a P → Value s u y a Q →
      Rule B s u c a R) : Large (Force c a R) := by
  apply ((Large.bound c).both (l.both r)).map
  rintro B ⟨hc,⟨hx,ha,fx⟩,hy,_,fy⟩
  refine ⟨hc,ha,fun s u cl => ?_⟩
  exact st B s u ((cl _ ha).2 _ hx _ hy).2.1 (fx s u cl) (fy s u cl) hc

theorem binder {c : M} {P : Prop} (e : Fin n → M) (t : Tm n) (p : Bd (n+1))
    (ih : ∀ η : Fin (n+1) → M, Large (Force (num p.code) (pack η) (bv η p)))
    (st : ∀ B s u, TB B (num t.code) (pack e) (tv e t) →
      Binder B s u (pack e) (num t.code) (num p.code) →
      (∀ i, lt i (S (tv e t)) → lt (pair i (pack e)) B ∧ mark s (num p.code) (pair i (pack e))) →
      (∀ i, lt i (tv e t) → (mark u (num p.code) (pair i (pack e)) ↔ bv (ext i e) p)) →
      Rule B s u c (pack e) P) :
    Large (Force c (pack e) P) := by
  have d := collect (S (tv e t)) _ (dp_force e p) (fun i => ih (ext i e))
  apply (((Large.bound c).both (Large.bound (pack e))).both ((large_term e t).both d)).map
  rintro B ⟨⟨hc,ha⟩,ht,h⟩
  refine ⟨hc,ha,fun s u cl => ?_⟩
  have hp := (h (num 0) (zero_lt_succ _)).1
  apply st B s u ht ((cl _ ha).2 _ ht.1 _ hp).2.2 _ _ hc
  · exact fun i hi => ⟨(h i hi).2.1, ((h i hi).2.2 s u cl).1⟩
  · exact fun i hi => ((h i (lt_trans hi (lt_succ_self _))).2.2 s u cl).2

theorem eventually (e : Fin n → M) (p : Bd n) :
    Large (Force (num p.code) (pack e) (bv e p)) := by
  induction p with
  | bot =>
    rw [Bd.code,num_pair,num_pair,bv_bot]
    apply ((Large.bound _).both (Large.bound _)).map
    rintro B ⟨hc,ha⟩
    exact ⟨hc,ha,fun _ _ cl => (cl _ ha).1 hc⟩
  | eq t r =>
    rw [Bd.code,num_pair,num_pair,bv_eq]
    exact atom e t r (fun _ _ _ h g k => (k _ _ h g).1)
  | lt t r =>
    rw [Bd.code,num_pair,num_pair,bv_lt]
    exact atom e t r (fun _ _ _ h g k => (k _ _ h g).2)
  | imp p q ih jh =>
    rw [Bd.code,num_pair,num_pair,bv_imp]
    apply binary (ih e) (jh e)
    intro B s u cl l r
    have g := (cl l.1 r.1).1
    rw [l.2,r.2] at g
    exact g
  | conj p q ih jh =>
    rw [Bd.code,num_pair,num_pair,bv_conj]
    apply binary (ih e) (jh e)
    intro B s u cl l r
    have g := (cl l.1 r.1).2
    rw [l.2,r.2] at g
    exact g
  | all t p ih =>
    rw [Bd.code,num_pair,num_pair,bv_all]
    apply binder e t p ih
    intro B s u ht cl marks ev hc
    obtain ⟨m,g⟩ := (cl _ ht marks).1 hc
    exact ⟨m,g.trans ⟨fun f i hi => (ev i hi).mp (f i hi),fun f i hi => (ev i hi).mpr (f i hi)⟩⟩
  | ex t p ih =>
    rw [Bd.code,num_pair,num_pair,bv_ex]
    apply binder e t p ih
    intro B s u ht cl marks ev hc
    obtain ⟨m,g⟩ := (cl _ ht marks).2 hc
    exact ⟨m,g.trans ⟨fun ⟨i,hi,f⟩ => ⟨i,hi,(ev i hi).mp f⟩,
      fun ⟨i,hi,f⟩ => ⟨i,hi,(ev i hi).mpr f⟩⟩⟩

end Cutoff

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem holds_complete (e : Fin n → M) (p : Bd n) (h : bv e p) :
    Holds (num p.code) (pack e) := by
  obtain ⟨L,v⟩ := Cutoff.eventually e p
  obtain ⟨hc,ha,f⟩ := v (S L) (lt_succ_self L)
  exact ⟨S L,hc,ha,fun s _ u _ cl => ⟨(f s u cl).1,(f s u cl).2.mpr h⟩⟩

end LTF.A.Model
