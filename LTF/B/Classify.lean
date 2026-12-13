import LTF.B.HeadFixed
import LTF.B.HeadScan

/-! Head classification for the three certificate formats of prfAt.
The Horn argument only needs to separate one record from the rule heads.
The splice argument reads the tape equation after opening all fourteen slots. -/

namespace LTF.B.HeadCheck
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal

variable {M : Type} [Ops M] {n : Nat}
open LTF.B.Internal.Replay

private theorem bindAll (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : ∀ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) → sat η p) :
    sat ρ (Internal.bind false n k p) := by
  induction k with
  | zero => exact h ρ (fun _ => rfl)
  | succ k ih =>
    change sat ρ (Internal.bind false n k (.all p))
    apply ih
    intro η he
    rw [sat]
    intro x
    apply h
    intro t
    rw [upN,val_lift,he]

private theorem bindEx (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : sat ρ (Internal.bind true n k p)) :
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

private theorem satRules (ρ : Fin n → M) (s x : Term n) (cs : List Clause)
    (h : ∀ c ∈ cs, ∀ γ : Fin c.arity → M, val ρ x = val γ c.head →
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
    intro hx _ _
    rw [satBit,he,he]
    exact h c (.head _) _ hx

/-- A nonzero atom forced by the bounded closure must occur as a head.
Code the complement of this single atom up through the closure bound.
The global elimination part of table also excludes targets above the bound. -/
private theorem forced (ρ : Fin n → M) (cs : List Clause) (a : Term n)
    (hn : val ρ a ≠ num 0) (hp : sat ρ (Horn.prov cs a)) :
    ∃ c ∈ cs, ∃ γ : Fin c.arity → M, val γ c.head = val ρ a := by
  apply Classical.byContradiction
  intro no
  rw [Horn.prov,sat_ex] at hp
  obtain ⟨b,hb⟩ := hp
  have hd : Definable (fun j : M => j ≠ val ρ a) :=
    dp_not (dp_eq (dt_var 0) (dt_const (val ρ a)))
  obtain ⟨s,put,get⟩ := table hd (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  refine get (val ρ a) (hs ?_) rfl
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    exact put _ (zero_lt_succ b) (Ne.symm hn)
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satRules
    intro c hc γ e
    rw [val_lift]
    apply put x (lt_succ.mpr lexb)
    intro ex
    exact no ⟨c,hc,γ,e.symm.trans ex⟩

theorem fixedHead (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) : Head (val ρ d) := by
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
  obtain ⟨c,hc,γ,eq⟩ := forced _ fixedRules a hn hl
  exact fixedHeads c hc γ _ w l _ (eq.trans he)

omit [IsPA M] in
private theorem blockHead (ρ : Fin n → M) (cs : List Clause) (d q : Term n) (w : Vec 14 n)
    (h : sat ρ (Splice.block cs d q w)) : Head (val ρ d) := by
  unfold Splice.block Splice.body at h
  have he := ((sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp h).2).2).2
  rw [sat,Splice.result] at he
  rw [he]
  exact mpTape ρ _ _ _ _

omit [IsPA M] in
theorem spliceHead (ρ : Fin n → M) (cs : List Clause) (d q : Term n)
    (h : sat ρ (splice cs d q)) : Head (val ρ d) := by
  unfold splice at h
  obtain ⟨η,up,hb⟩ := bindEx ρ 14 _ h
  rw [← up d]
  exact blockHead η _ _ _ _ hb

theorem checkedHead (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (prfAt d q)) : Head (val ρ d) := by
  rw [prfAt,satUnion,satUnion] at h
  rcases h with hs|hf|hp
  · exact directHead ρ d q hs
  · exact fixedHead ρ d q hf
  · exact spliceHead ρ _ d q hp

end LTF.B.HeadCheck

namespace LTF.B
open LTF.A.Model

/-- The empty-context sequent for the actual binary checker on the original tape. -/
theorem classify : LTF.I.Lines.Classify := by
  unfold I.Lines.Classify
  apply I.consequence
  intro M _ _ ρ _
  rw [sat,sat_ex]
  rintro ⟨q,hq⟩
  have head := HeadCheck.checkedHead (ext q ρ) (.var 1) (.var 0) hq
  exact HeadCheck.realize ρ head rfl

end LTF.B
