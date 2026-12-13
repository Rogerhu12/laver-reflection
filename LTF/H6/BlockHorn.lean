import LTF.H6.BlockSyntax
import LTF.B.HeadModel
import LTF.B.HornPA
import LTF.A.HoldsCollection

/-! Adapted from LA6/Horn. Inverting one translation rule in an arbitrary model of PA.
A forced atom has a last rule with forced premises. To see this, take
the definable set of forced atoms minus the alleged exception, truncated
at the bound in the original test. -/

namespace LTF.H6.Binders
open Laver.Arith (Proof Form Term)
open LTF.A.Model
open LTF.B.Internal
open LTF.B.HeadCheck (satBit satLe table nonzero)
variable {M : Type} [Ops M] {n : Nat}
set_option maxRecDepth 2048
set_option pp.proofs false

private def atom (cs : List Clause) (x : M) :=
  sat (fun _ : Fin 1 => x) (Horn.prov cs (.var 0))

private theorem atomAt (ρ : Fin n → M) (cs : List Clause) (t : Term n) :
    sat ρ (Horn.prov cs t) ↔ atom cs (val ρ t) := by
  have h := sat_sub ρ (fun _ : Fin 1 => t) (Horn.prov cs (.var 0))
  rw [Horn.sub_prov] at h
  exact h

private theorem atomDef (cs : List Clause) : Definable (atom (M := M) cs) :=
  Cutoff.dp_sat (n := 1) (Horn.prov cs (.var 0)) (fun e _ => e 0) (fun _ => dt_var 0)

private theorem bindRules (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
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

variable [IsPA M]

private theorem fireAtom {cs : List Clause} {c : Clause} (hc : c ∈ cs)
    (γ : Fin c.arity → M) (l : atom cs (val γ c.lhs)) (r : atom cs (val γ c.rhs)) :
    atom cs (val γ c.head) := by
  have d : Proof [Horn.prov cs c.lhs, Horn.prov cs c.rhs] (Horn.prov cs c.head) := by
    have f := Horn.fire (Γ := [Horn.prov cs c.lhs, Horn.prov cs c.rhs]) hc (ids c.arity)
    rw [tId,tId,tId] at f
    exact f (.here _ _) (.hyp (.tail _ (.head _)))
  exact (atomAt ..).mp (sound (Proof.intro (Proof.intro d)) γ
    ((atomAt ..).mpr r) ((atomAt ..).mpr l))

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
    apply bindRules
    intro η he
    simp only [Horn.action,sat,satBit,he,val_sub]
    exact h c (.head _) _

private theorem forced (ρ : Fin n → M) (cs : List Clause) (a : Term n)
    (hn : val ρ a ≠ num 0) (hp : sat ρ (Horn.prov cs a)) :
    ∃ c ∈ cs, ∃ γ : Fin c.arity → M, val γ c.head = val ρ a ∧
      atom cs (val γ c.lhs) ∧ atom cs (val γ c.rhs) := by
  apply Classical.byContradiction
  intro no
  rw [Horn.prov,sat_ex] at hp
  obtain ⟨b,hb⟩ := hp
  have hd : Definable (fun j : M => j ≠ val ρ a ∧ atom cs j) :=
    dp_and (dp_not (dp_eq (dt_var 0) (dt_const (val ρ a)))) (atomDef cs)
  obtain ⟨s,put,get⟩ := table hd (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  refine (get (val ρ a) (hs ?_)).1 rfl
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    exact put _ (zero_lt_succ b) ⟨Ne.symm hn,(atomAt ρ cs (.num 0)).mp
      (sound (Horn.zero cs) ρ)⟩
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satRules
    intro c hc γ e hl hr
    rw [val_lift] at hl hr ⊢
    have l := (get _ hl).2
    have r := (get _ hr).2
    apply put x (lt_succ.mpr lexb)
    refine ⟨fun ex => no ⟨c,hc,γ,e.symm.trans ex,l,r⟩,?_⟩
    change x = val γ c.head at e
    rw [e]
    exact fireAtom hc γ l r

private def blockCode (k c d p : M) :=
  pair (num 5) (pair k (pair c (pair d (pair p (num 0)))))

omit [IsPA M] in
private theorem provAtom (k c d p : M) :
    Prov k c d p ↔ atom I.Translate.program (blockCode k c d p) :=
  atomAt (ext k (ext c (ext d (ext p (Fin.elim0 : Fin 0 → M)))))
    I.Translate.program (nodeT 5 [.var 0,.var 1,.var 2,.var 3])

private theorem diff {j : Nat} (h : j ≠ 5) : (num j : M) ≠ num 5 :=
  sound (A.Outer.neNum (x := j) (y := 5) h) (M := M) Fin.elim0

private theorem wrongTag {k c d p : M} {j : Nat} (hj : j ≠ 5) (γ : Fin n → M)
    (xs : List (Term n)) (h : val γ (nodeT j xs) = blockCode (S k) c d p) : False :=
  diff (M := M) hj (pair_inj h).1

private theorem splitHead {k c d p : M} (r : Clause) (hr : r ∈ I.Translate.program)
    (γ : Fin r.arity → M) (e : val γ r.head = blockCode (S k) c d p)
    (l : atom I.Translate.program (val γ r.lhs)) :
    ∃ u, Prov k c (S d) u ∧ p = wrapper d u := by
  rw [I.Translate.program,List.mem_append] at hr
  rcases hr with h|h
  · simp only [I.Translate.terms,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (wrongTag (j := 3) (by decide) γ _ e).elim
  · simp only [I.Translate.formulas,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (wrongTag (j := 4) (by decide) γ _ e).elim
    · exact (succ_ne_zero k (pair_inj (pair_inj e).2).1.symm).elim
    · change Fin 10 → M at γ
      change blockCode (S (γ 5)) (γ 0) (γ 2) (wrapper (γ 2) (γ 3)) = _ at e
      change atom I.Translate.program (blockCode (γ 5) (γ 0) (S (γ 2)) (γ 3)) at l
      have h₁ := pair_inj (pair_inj e).2
      have h₂ := pair_inj h₁.2
      have h₃ := pair_inj h₂.2
      have hk := succ_inj h₁.1
      refine ⟨γ 3, (provAtom ..).mpr ?_,?_⟩
      · rw [← hk, ← h₂.1, ← h₃.1]
        exact l
      · rw [← h₃.1]
        exact (pair_inj h₃.2).1.symm
    · exact (wrongTag (j := 6) (by decide) γ _ e).elim

/-- The output under the binder still satisfies the same internal Horn test. -/
theorem invert {k c d p : M} (h : Prov (S k) c d p) :
    ∃ u, Prov k c (S d) u ∧ p = wrapper d u := by
  have t := (provAtom ..).mp h
  unfold atom at t
  obtain ⟨r,hr,γ,e,l,_⟩ := forced (fun _ : Fin 1 => blockCode (S k) c d p)
    I.Translate.program (.var 0) (nonzero _ _) t
  exact splitHead r hr γ e l

#print axioms invert
end LTF.H6.Binders
