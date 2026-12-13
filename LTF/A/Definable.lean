import LTF.A.Model
import LTF.A.PairPA

namespace LTF.A.Model
open Laver.Arith (Term Form)
variable {M : Type} [Ops M] {n k : Nat}

def join (ρ : Fin k → M) : {n : Nat} → (Fin n → M) → Fin (k+n) → M
  | 0, _ => ρ
  | _+1, e => ext (e 0) (join ρ (fun j => e j.succ))

def param (n : Nat) (i : Fin k) : Fin (k+n) :=
  match n with
  | 0 => i
  | n+1 => (param n i).succ

def slot {n : Nat} : Fin n → Fin (k+n) :=
  match n with
  | 0 => Fin.elim0
  | _+1 => fun i => Fin.cases 0 (fun j => (slot j).succ) i

omit [Ops M] in
theorem join_param (ρ : Fin k → M) (e : Fin n → M) (i : Fin k) :
    join ρ e (param n i) = ρ i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun j => e j.succ)

omit [Ops M] in
theorem join_slot (ρ : Fin k → M) (e : Fin n → M) (i : Fin n) :
    join ρ e (slot i) = e i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun r => e r.succ) j

def Cover (l : List M) (ρ : Fin k → M) := ∀ x ∈ l, ∃ i, ρ i = x
omit [Ops M] in
theorem Cover.left {a b : List M} {ρ : Fin k → M} (h : Cover (a ++ b) ρ) : Cover a ρ :=
  fun x hx => h x (List.mem_append_left _ hx)
omit [Ops M] in
theorem Cover.right {a b : List M} {ρ : Fin k → M} (h : Cover (a ++ b) ρ) : Cover b ρ :=
  fun x hx => h x (List.mem_append_right _ hx)

def DT (f : (Fin n → M) → M) :=
  ∃ l : List M, ∀ {k} (ρ : Fin k → M), Cover l ρ →
    ∃ t : Term (k+n), ∀ e, val (join ρ e) t = f e

def DP (P : (Fin n → M) → Prop) :=
  ∃ l : List M, ∀ {k} (ρ : Fin k → M), Cover l ρ →
    ∃ p : Form (k+n), ∀ e, sat (join ρ e) p ↔ P e

def Definable (P : M → Prop) := DP (n:=1) (fun e => P (e 0))
def Definable₂ (P : M → M → Prop) := DP (n:=2) (fun e => P (e 0) (e 1))

theorem dt_var (i : Fin n) : DT (M:=M) (fun e => e i) :=
  ⟨[],fun ρ _ => ⟨.var (slot i), fun e => join_slot ρ e i⟩⟩
theorem dt_const (c : M) : DT (n:=n) (fun _ => c) := by
  refine ⟨[c],fun ρ h => ?_⟩
  obtain ⟨i,e⟩ := h c (by simp)
  exact ⟨.var (param n i),fun a => (join_param ρ a i).trans e⟩

variable {f g : (Fin n → M) → M} {P Q : (Fin n → M) → Prop}

theorem dt_add (a : DT f) (b : DT g) : DT (fun e => add (f e) (g e)) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.add s t),fun e => ?_⟩
  simp only [val,hs,ht]

theorem dt_mul (a : DT f) (b : DT g) : DT (fun e => mul (f e) (g e)) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.mul s t),fun e => ?_⟩
  simp only [val,hs,ht]

theorem dt_pow (a : DT f) (b : DT g) : DT (fun e => pow (f e) (g e)) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.pow s t),fun e => ?_⟩
  simp only [val,hs,ht]

theorem dp_eq (a : DT f) (b : DT g) : DP (fun e => f e = g e) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.eq s t),fun e => ?_⟩
  simp only [sat,hs,ht]

theorem dp_lt (a : DT f) (b : DT g) : DP (fun e => lt (f e) (g e)) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.lt s t),fun e => ?_⟩
  simp only [sat,hs,ht]

theorem dp_imp (a : DP P) (b : DP Q) : DP (fun e => P e → Q e) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.imp s t),fun e => ?_⟩
  simp only [sat,hs,ht]

theorem dp_and (a : DP P) (b : DP Q) : DP (fun e => P e ∧ Q e) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.and s t),fun e => ?_⟩
  rw [sat_and,hs,ht]

theorem dp_or (a : DP P) (b : DP Q) : DP (fun e => P e ∨ Q e) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.imp (.neg s) t),fun e => ?_⟩
  rw [sat,sat,hs,ht,← Classical.or_iff_not_imp_left]

theorem dp_iff (a : DP P) (b : DP Q) : DP (fun e => P e ↔ Q e) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨s,hs⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  refine ⟨(.iff s t),fun e => ?_⟩
  rw [sat_iff,hs,ht]
theorem dp_not (a : DP P) : DP (fun e => ¬P e) := by
  obtain ⟨l,u⟩ := a
  refine ⟨l,fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h
  exact ⟨.neg p,fun e => not_congr (hp e)⟩

theorem dp_all {R : (Fin n → M) → M → Prop}
    (a : DP (n:=n+1) (fun e => R (fun i => e i.succ) (e 0))) : DP (fun e => ∀ x, R e x) := by
  obtain ⟨l,u⟩ := a
  refine ⟨l,fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h
  exact ⟨.all p,fun e => forall_congr' fun x => hp (ext x e)⟩

theorem dp_ex {R : (Fin n → M) → M → Prop}
    (a : DP (n:=n+1) (fun e => R (fun i => e i.succ) (e 0))) : DP (fun e => ∃ x, R e x) := by
  obtain ⟨l,u⟩ := a
  refine ⟨l,fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h
  exact ⟨.ex p,fun e => (sat_ex ..).trans (exists_congr fun x => hp (ext x e))⟩

theorem app₁ {R : M → Prop} (d : Definable R) (a : DT f) :
    DP (fun e => R (f e)) := by
  obtain ⟨l,u⟩ := d
  obtain ⟨r,v⟩ := a
  refine ⟨l ++ r,fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right
  let s : Laver.Arith.Sub (_+1) (_+n) := Fin.cases t (fun i => .var (param n i))
  refine ⟨p.sub s,fun e => ?_⟩
  rw [sat_sub]
  have eh : (fun i => val (join ρ e) (s i)) = ext (f e) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht e
    · exact join_param ρ e j
  rw [eh]
  exact hp (fun _ => f e)

theorem app₂ {R : M → M → Prop} (d : Definable₂ R) (a : DT f) (b : DT g) :
    DP (fun e => R (f e) (g e)) := by
  obtain ⟨l,u⟩ := d
  obtain ⟨r,v⟩ := a
  obtain ⟨r',w⟩ := b
  refine ⟨l ++ (r ++ r'),fun ρ h => ?_⟩
  obtain ⟨p,hp⟩ := u ρ h.left
  obtain ⟨t,ht⟩ := v ρ h.right.left
  obtain ⟨t',ht'⟩ := w ρ h.right.right
  let s : Laver.Arith.Sub (_+2) (_+n) := Fin.cases t (fun i =>
    Fin.cases t' (fun j => .var (param n j)) i)
  refine ⟨p.sub s,fun e => ?_⟩
  rw [sat_sub]
  have eh : (fun i => val (join ρ e) (s i)) = ext (f e) (ext (g e) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht e
    · refine Fin.cases ?_ (fun r => ?_) j
      · exact ht' e
      · exact join_param ρ e r
  rw [eh]
  exact hp (ext (f e) (fun _ => g e))

variable [IsPA M]
theorem induction_on {P : M → Prop} (x : M) (hP : Definable P)
    (base : P (num 0)) (step : ∀ t, P t → P (S t)) : P x := by
  obtain ⟨l,h⟩ := hP
  let ρ : Fin l.length → M := l.get
  have hc : Cover l ρ := by
    intro y hy
    obtain ⟨i,e⟩ := List.mem_iff_get.mp hy
    exact ⟨i,e⟩
  obtain ⟨p,hp⟩ := h ρ hc
  have spec (z : M) : sat (ext z ρ) p ↔ P z := hp (fun _ => z)
  have ax := IsPA.ax (.induction p) ρ
  rw [sat,sat_inst,sat,sat] at ax
  apply (spec x).mp
  refine ax ((spec _).mpr base) ?_ x
  intro t
  rw [sat,sat_sub]
  have eq : (fun i => val (ext t ρ) (Laver.Arith.succSub _ i)) = ext (S t) ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [eq,spec,spec]
  exact step t

theorem pair_inj {x y u v : M} (h : pair x y = pair u v) : x = u ∧ y = v := by
  have p := sound Outer.PairPA.recoverAll (M:=M) Fin.elim0
  simp only [sat, sat_and] at p
  exact p y v x u h

theorem oddEven (x y : M) : S (mul (num 2) x) ≠ mul (num 2) y :=
  sound (Outer.PairPA.oddEven (.var (0 : Fin 2)) (.var 1)) (ext x (ext y Fin.elim0))

macro "definable" : tactic =>
  `(tactic| (try unfold LTF.A.Model.Definable) <;> (try unfold LTF.A.Model.Definable₂)
            <;> repeat' first
              | apply LTF.A.Model.dt_var
              | apply LTF.A.Model.dt_const
              | apply LTF.A.Model.dt_add
              | apply LTF.A.Model.dt_mul
              | apply LTF.A.Model.dt_pow
              | apply LTF.A.Model.dp_eq
              | apply LTF.A.Model.dp_lt
              | apply LTF.A.Model.dp_not
              | apply LTF.A.Model.dp_and
              | apply LTF.A.Model.dp_or
              | apply LTF.A.Model.dp_iff
              | apply LTF.A.Model.dp_imp
              | apply LTF.A.Model.dp_all
              | apply LTF.A.Model.dp_ex
              | (apply LTF.A.Model.app₁; assumption)
              | (apply LTF.A.Model.app₂; assumption))

end LTF.A.Model
