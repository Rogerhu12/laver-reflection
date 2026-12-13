import LTF.LA34.Syntax
import LTF.B.Classify

/-! Formation for arbitrary Horn and spliced certificates. For the fixed
catalogue a closed finite bit table can impose formation on both fields
of every numeral ticket as well as on the conclusion of every record.
The Horn elimination below follows I4's bounded-table argument. -/
namespace LTF.LA34
open Laver.Arith (Term Form)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
variable {M : Type} [Ops M] {n : Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace FixedSyntax

private def invariant (P : M → Prop) (x : M) : Prop :=
  (∀ d w l q : M, x = recCode d w l q → P q) ∧
  (∀ i a b : M, x = B.HeadCheck.three 1 i a b → P a ∧ P b)

private theorem invariantDef (P : M → Prop) (hp : Definable P) :
    Definable (invariant P) := by
  unfold Definable invariant recCode B.HeadCheck.three
  repeat' first
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | (apply app₁; assumption)

variable [IsPA M]

private def Good (x : M) : Prop := invariant Formed x

private theorem empty : Good (num 0 : M) := by
  constructor
  · intro d w l q e
    exact (nonzero _ _ e.symm).elim
  · intro i a b e
    exact (nonzero _ _ e.symm).elim

private theorem recordOK (ρ : Fin n → M) (p : RecT n) (a : Term n)
    (ha : Formed (val ρ a)) : Good (val ρ (verified p a)) := by
  change Good (recCode (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a))
  constructor
  · intro d w l q e
    have h := pair_inj (pair_inj e).2
    have j := pair_inj h.2
    have k := pair_inj j.2
    rw [← (pair_inj k.2).1]
    exact ha
  · intro i x y e
    exact (oneNe (pair_inj e).1.symm).elim

private theorem numberOK (ρ : Fin n → M) (i a b : Term n)
    (ha : Formed (val ρ a)) (hb : Formed (val ρ b)) :
    Good (val ρ (ticket i a b)) := by
  change Good (B.HeadCheck.three 1 (val ρ i) (val ρ a) (val ρ b))
  constructor
  · intro d w l q e
    exact (oneNe (pair_inj e).1).elim
  · intro j x y e
    have h := pair_inj (pair_inj e).2
    have k := pair_inj h.2
    rw [← k.1,← (pair_inj k.2).1]
    exact ⟨ha,hb⟩

private theorem packOK (ρ : Fin n → M) (v : Nat) (a b : Term n)
    (ha : Formed (val ρ a)) (hb : Formed (val ρ b)) :
    Formed (val ρ (packT v a b)) :=
  Formed.neg (Formed.all (num v) (Formed.imp ha (Formed.neg hb)))

private theorem template (ρ : Fin 9 → M) (a : X)
    (h : Good (val ρ numbers)) : Formed (val ρ (expr Circuit.regs a)) := by
  have hh := h.2 (ρ 0) (ρ 1) (ρ 2) rfl
  induction a with
  | lit a => exact formedNum a
  | num v =>
    change Formed (val ρ (Circuit.num v))
    rw [Circuit.num]
    apply packOK
    · unfold Circuit.prev
      split
      · exact hh.1
      · exact hh.2
    · exact formedNum (succAt (1-v) v)
  | neg _ ih => exact Formed.neg ih
  | imp _ _ ih jh => exact Formed.imp ih jh
  | all i _ ih => exact Formed.all (num i) ih

private def Gives (K : Type) [Ops K] (c : Clause) : Prop :=
  ∀ ρ : Fin c.arity → K, Good (val ρ c.lhs) → Good (val ρ c.rhs) → Good (val ρ c.head)

private theorem seed : Gives M seedNum := by
  intro ρ _ _
  exact numberOK ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
    (formedNum (nm 0 0)) (formedNum (nm 0 1))

private theorem step : Gives M stepNum := by
  intro ρ h _
  change Fin 3 → M at ρ
  have hh := h.2 (ρ 0) (ρ 1) (ρ 2) rfl
  exact numberOK ρ (Laver.Arith.next (.var 0))
    (packT 1 (.var 2) (.num (succAt 1 0).code))
    (packT 0 (.var 1) (.num (succAt 0 1).code))
    (packOK ρ 1 (.var 2) (.num (succAt 1 0).code) hh.2 (formedNum (succAt 1 0)))
    (packOK ρ 0 (.var 1) (.num (succAt 0 1).code) hh.1 (formedNum (succAt 0 1)))

private theorem start (v : Nat) : Gives M (startClause v) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let f := X.imp (X.num v) (X.natAt v)
  change Good (val ρ ((verified (Circuit.old v) (expr Circuit.regs f)).sub σ))
  rw [val_sub]
  apply recordOK
  apply template
  rw [← val_sub ρ σ numbers]
  change Good (val ρ (numbers.sub (Trace.first machine)))
  rw [initial_numbers]
  exact numberOK ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
    (formedNum (nm 0 0)) (formedNum (nm 0 1))

private theorem directOK (e : Unary) : Gives M (direct e) := by
  intro ρ h _
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  exact recordOK ρ (singleT (nodeT 8 [.var 0]) a) a
    (packOK ρ 0 (.var 1) (.num e.body.code) (h.2 (ρ 0) (ρ 1) (ρ 2) rfl).1 (formedNum e.body))

private theorem extraOK (e : Unary) : Gives M (extra e) := by
  intro ρ h _
  exact recordOK ρ (Circuit.schemeT e) (expr Circuit.regs (X.two e)) (template ρ _ h)

private theorem modusOK : Gives M modus := by
  intro ρ h _
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0,.var 1,.var 2,nodeT 3 [.var 6,.var 7]⟩
  let u : RecT 8 := ⟨.var 3,.var 4,.var 5,.var 6⟩
  have f := h.1 (ρ 0) (ρ 1) (ρ 2) (binaryCode 3 (ρ 6) (ρ 7)) rfl
  exact recordOK ρ (mpT p u (.var 6) (.var 7)) (.var 7) (Formed.split f).2

private theorem genOK (x : Nat) : Gives M («generalize» x) := by
  intro ρ h _
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0,.var 1,.var 2,.var 3⟩
  exact recordOK ρ (genT x (.var 3) p) (nodeT 4 [.num x,.var 3])
    (Formed.all (num x) (h.1 (ρ 0) (ρ 1) (ρ 2) (ρ 3) rfl))

private theorem leafOK (p : B.Plan) (a : X) : Gives M (leaf p a) := by
  intro ρ h _
  exact recordOK ρ (emit Circuit.regs p) (expr Circuit.regs a) (template ρ a h)

private theorem libraryOK {u : Bool} {p : B.Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, Gives M c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modusOK
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library,List.mem_cons] at hc
    rcases hc with rfl|h
    · exact genOK x
    · exact i _ h
  | _ =>
    simp only [library,List.forall_mem_singleton]
    exact leafOK _ _

private theorem fixedOK (c : Clause) (hc : c ∈ fixedRules) : Gives M c := by
  simp only [fixedRules,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact directOK _
  · exact seed
  · exact step
  · exact start 0
  · exact start 1
  · exact extraOK _
  · exact modusOK
  · exact libraryOK (stepBlock 0 (by decide)).typed _ h
  · exact libraryOK (stepBlock 1 (by decide)).typed _ h
  · exact libraryOK (condBlock embedding sigmaHat).typed _ h

omit [IsPA M] in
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

omit [IsPA M] in
private theorem takeFields (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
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

/-- The same bounded table handles every firing below b. The elimination
half of table imposes the invariant on premises without any side bound. -/
private theorem checked (ρ : Fin n → M) (a : Term n)
    (h : sat ρ (Horn.prov fixedRules a)) : invariant Formed (val ρ a) := by
  rw [Horn.prov,sat_ex] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨s,put,get⟩ := B.HeadCheck.table (invariantDef Formed formedDef) (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,satBit,val_lift,val_lift] at hs
  refine get (val ρ a) (hs ?_)
  rw [Horn.closed,sat_and]
  constructor
  · rw [satBit]
    exact put _ (zero_lt_succ b) empty
  · rw [sat]
    intro x
    rw [sat]
    intro hx
    have lexb := satLe _ _ _ hx
    rw [val_lift,val_lift] at lexb
    apply satRules
    intro c hc γ e l r
    rw [val_lift] at l r ⊢
    apply put x (lt_succ.mpr lexb)
    change x = val γ c.head at e
    rw [e]
    exact fixedOK c hc γ (get _ l) (get _ r)

private theorem record (ρ : Fin n → M) (a : Term n) (d w l q : M)
    (e : val ρ a = recCode d w l q) (h : sat ρ (Horn.prov fixedRules a)) :
    Formed q :=
  (checked ρ a h).1 d w l q e

private theorem blockFormed (ρ : Fin n → M) (d q : Term n) (w : Vec 14 n)
    (h : sat ρ (Splice.block fixedRules d q w)) : Formed (val ρ q) := by
  unfold Splice.block Splice.body at h
  have hp := ((sat_and ..).mp h).1
  let t : RecT n := ⟨w 0,w 1,w 2,w 3⟩
  let a := verified t (nodeT 3 [w 12,nodeT 3 [w 13,q]])
  have f := record ρ a (val ρ (w 0)) (val ρ (w 1)) (val ρ (w 2))
    (binaryCode 3 (val ρ (w 12)) (binaryCode 3 (val ρ (w 13)) (val ρ q))) rfl hp
  exact (Formed.split (Formed.split f).2).2

end FixedSyntax

variable [IsPA M]

theorem fixedFormed {d w l q : M}
    (h : sat (ext (recCode d w l q) Fin.elim0) (Horn.prov fixedRules (.var 0))) :
    Formed q :=
  FixedSyntax.record (ext (recCode d w l q) Fin.elim0) (.var 0) d w l q rfl h

theorem fixedFormedAt (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) : Formed (val ρ q) := by
  change sat ρ (.ex (.ex (Horn.prov fixedRules
    (nodeT 0 [d.lift.lift,.var 1,.var 0,q.lift.lift])))) at h
  rw [sat_ex] at h
  obtain ⟨w,h⟩ := h
  obtain ⟨l,hl⟩ := (sat_ex ..).mp h
  let a : Term (n+2) := nodeT 0 [d.lift.lift,.var 1,.var 0,q.lift.lift]
  have e : val (ext l (ext w ρ)) a = recCode (val ρ d) w l (val ρ q) := by
    simp only [a,nodeT,listT,valPair,val_lift]
    rfl
  exact FixedSyntax.record _ a _ _ _ _ e hl

/-- In a splice the left record certifies a → (b → q). This already
gives formation of q, a and b without decoding the middle tape. -/
theorem spliceFormedAt (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (splice fixedRules d q)) : Formed (val ρ q) := by
  unfold splice at h
  obtain ⟨η,up,hb⟩ := FixedSyntax.takeFields ρ 14 _ h
  rw [← up q]
  exact FixedSyntax.blockFormed η _ _ _ hb

#print axioms fixedFormed
#print axioms fixedFormedAt
#print axioms spliceFormedAt
end LTF.LA34
