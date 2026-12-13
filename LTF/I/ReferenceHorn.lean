import LTF.B.Classify

/-! Invert bounded Horn proofs in an arbitrary PA model.  Restrict the
comprehension table to provable atoms, so both premises of the last step
remain available with their exact fields. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal
open LTF.B.Internal.Replay
variable {M : Type} [Ops M] {n : Nat}

def Checked (d q : M) := sat (ext d (ext q Fin.elim0)) B.prfTE
def impCode (a b : M) := pair (num 3) (pair a (pair b (num 0)))
def allCode (x a : M) := pair (num 4) (pair x (pair a (num 0)))

def Proved (cs : List Clause) (x : M) : Prop :=
  sat (ext x Fin.elim0) (Horn.prov cs (.var 0))

theorem satProved (ρ : Fin n → M) (cs : List Clause) (a : Term n) :
    sat ρ (Horn.prov cs a) ↔ Proved cs (val ρ a) := by
  let σ : Laver.Arith.Sub 1 n := fun _ => a
  have e := sat_sub ρ σ (Horn.prov cs (.var 0))
  rw [Horn.sub_prov] at e
  have he : (fun i => val ρ (σ i)) = ext (val ρ a) Fin.elim0 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [he] at e
  exact e

theorem proved_def (cs : List Clause) : Definable (Proved (M := M) cs) := by
  refine ⟨[],fun ρ _ => ⟨Horn.prov cs (.var (slot 0)),fun e => ?_⟩⟩
  rw [satProved,val,join_slot]

private theorem bindAll (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : ∀ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) → sat η p) :
    sat ρ (B.Internal.bind false n k p) := by
  induction k with
  | zero => exact h ρ (fun _ => rfl)
  | succ k ih =>
    change sat ρ (B.Internal.bind false n k (.all p))
    apply ih
    intro η he
    rw [sat]
    intro x
    apply h
    intro t
    rw [upN,val_lift,he]

theorem bindEx (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : sat ρ (B.Internal.bind true n k p)) :
    ∃ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) ∧ sat η p := by
  induction k with
  | zero => exact ⟨ρ,fun _ => rfl,h⟩
  | succ k ih =>
    obtain ⟨η,he,hx⟩ := ih (.ex p) h
    obtain ⟨x,hp⟩ := (sat_ex ..).mp hx
    refine ⟨ext x η,?_,hp⟩
    intro t
    rw [upN,val_lift,he]

variable [IsPA M]

private theorem fire (cs : List Clause) (c : Clause) (hc : c ∈ cs)
    (γ : Fin c.arity → M) (hl : Proved cs (val γ c.lhs))
    (hr : Proved cs (val γ c.rhs)) : Proved cs (val γ c.head) := by
  have p : Proof [Horn.prov cs (c.lhs.sub (ids c.arity)), Horn.prov cs (c.rhs.sub (ids c.arity))]
      (Horn.prov cs (c.head.sub (ids c.arity))) :=
    Horn.fire hc (ids c.arity) (.here _ _) (.hyp (.tail _ (.head _)))
  have h := sound (Proof.intro (Proof.intro p)) γ
  simp only [sat,satProved,val_sub,ids,val] at h
  exact h hr hl

private theorem satRules (ρ : Fin n → M) (s x : Term n) (cs : List Clause)
    (h : ∀ c ∈ cs, ∀ γ : Fin c.arity → M, val ρ x = val γ c.head →
      A.Model.bit (val ρ s) (val γ c.lhs) → A.Model.bit (val ρ s) (val γ c.rhs) →
      A.Model.bit (val ρ s) (val ρ x)) : sat ρ (Horn.rules s x cs) := by
  induction cs with
  | nil => change val ρ x = val ρ x; rfl
  | cons c cs ih =>
    rw [Horn.rules,sat_and]
    refine ⟨?_,ih (fun r hr => h r (.tail _ hr))⟩
    unfold Horn.clause
    apply bindAll
    intro η he
    rw [Horn.action,sat,sat,he,val_sub]
    intro hx hl hr
    rw [satBit,he,val_sub] at hl hr
    rw [satBit,he,he]
    exact h c (.head _) _ hx hl hr

theorem splitHorn (ρ : Fin n → M) (cs : List Clause) (a : Term n)
    (hn : val ρ a ≠ num 0) (hp : sat ρ (Horn.prov cs a)) :
    ∃ c ∈ cs, ∃ γ : Fin c.arity → M, val γ c.head = val ρ a ∧
      Proved cs (val γ c.lhs) ∧ Proved cs (val γ c.rhs) := by
  apply Classical.byContradiction
  intro no
  rw [Horn.prov,sat_ex] at hp
  obtain ⟨b,hb⟩ := hp
  have hd : Definable (fun j : M => Proved cs j ∧ j ≠ val ρ a) :=
    dp_and (proved_def cs) (dp_not (dp_eq (dt_var 0) (dt_const (val ρ a))))
  obtain ⟨s,put,get⟩ := table hd (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  refine (get (val ρ a) (hs ?_)).2 rfl
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    refine put _ (zero_lt_succ b) ⟨?_,Ne.symm hn⟩
    exact (satProved (M := M) Fin.elim0 cs (.num 0)).mp (sound (Horn.zero cs) _)
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satRules
    intro c hc γ e l r
    rw [val_lift] at l r ⊢
    have hl := (get _ l).1
    have hr := (get _ r).1
    apply put x (lt_succ.mpr lexb)
    change x = val γ c.head at e
    refine ⟨?_,fun ex => no ⟨c,hc,γ,e.symm.trans ex,hl,hr⟩⟩
    change Proved cs x
    rw [e]
    exact fire cs c hc γ hl hr

theorem fixedInversion (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) :
    ∃ w l, ∃ c ∈ fixedRules, ∃ γ : Fin c.arity → M,
      val γ c.head = recCode (val ρ d) w l (val ρ q) ∧
        Proved fixedRules (val γ c.lhs) ∧ Proved fixedRules (val γ c.rhs) := by
  change sat ρ (.ex (.ex (Horn.prov fixedRules
    (nodeT 0 [d.lift.lift,.var 1,.var 0,q.lift.lift])))) at h
  rw [sat_ex] at h
  obtain ⟨w,h⟩ := h
  obtain ⟨l,hl⟩ := (sat_ex ..).mp h
  let a : Term (n+2) := nodeT 0 [d.lift.lift,.var 1,.var 0,q.lift.lift]
  have he : val (ext l (ext w ρ)) a = recCode (val ρ d) w l (val ρ q) := by
    simp only [a,nodeT,listT,valPair,val_lift]
    rfl
  have hn : val (ext l (ext w ρ)) a ≠ num 0 := by
    rw [he]
    exact nonzero _ _
  obtain ⟨c,hc,γ,eq,h₁,h₂⟩ := splitHorn _ fixedRules a hn hl
  exact ⟨w,l,c,hc,γ,eq.trans he,h₁,h₂⟩

omit [IsPA M] in
theorem checkProved (d w l q : M) (h : Proved fixedRules (recCode d w l q)) :
    Checked d q := by
  unfold Checked B.prfTE
  rw [prfAt,satUnion,satUnion]
  right
  left
  change sat (ext d (ext q Fin.elim0)) (.ex (.ex (Horn.prov fixedRules
    (nodeT 0 [.var 2,.var 1,.var 0,.var 3]))))
  simp only [sat_ex,satProved]
  exact ⟨w,l,h⟩

end LTF.I.References
