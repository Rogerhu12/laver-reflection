import LTF.LA2.Direct
import LTF.B.Compute

/-! Inversion of the fixed catalogue for a logical origin. Adapted from
B.HeadFixed, B.Classify and the two-field argument of LZ.Horn. Keep the
compiler templates separate from checks in the raw machine. -/
namespace LTF.LA2.Catalogue
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B
open LTF.B.HeadCheck
open LTF.B.Internal
open LTF.B.Internal.Replay

variable {M : Type} [Ops M] {n : Nat}

set_option maxRecDepth 4096

open Checker (arrow quant opposite)

/-- Each constructor remembers the source and the output together.
A distribution clause retains the compiler's occurrence test on X.
It makes no freshness claim about arbitrary register contents. -/
inductive Built : M → M → Prop where
  | k (a b : M) :
      Built (H.pack 0 [a,b]) (arrow a (arrow b a))
  | s (a b c : M) :
      Built (H.pack 1 [a,b,c]) (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c)))
  | contra (a b : M) :
      Built (H.pack 2 [a,b]) (arrow (arrow (opposite b) (opposite a)) (arrow a b))
  | selfInst (x a : M) :
      Built (H.pack 3 [x,x,a]) (arrow (quant x a) a)
  | dist (ρ : Fin 9 → M) (x : Nat) (a b : X) (fresh : a.occurs x = false) :
      Built (H.pack 4 [num x,val ρ (expr Circuit.regs a),val ρ (expr Circuit.regs b)])
        (val ρ (expr Circuit.regs (X.imp (X.all x (X.imp a b)) (X.imp a (X.all x b)))))

def Source (d q : M) : Prop :=
  ∀ a p i z, lt i (num 7) → d = row a (one 0 (pair i z)) p →
    q = a ∧ (Runs B.Raw.logical (pair (pair i z) q) (num 1) ∨ Built (pair i z) q)

variable [IsPA M]

private theorem checkedTape {p : Tape} {a : Fm} (h : check .zf p a = true) :
    Source (num (tapeCode p) : M) (num a.code) := by
  have ok : Prf_TE (tapeCode p) a.code = true :=
    (Prf_code TE p a).trans (lift_check embedding h)
  have pass := sound (B.Raw.scan_num ok) (M := M) Fin.elim0
  rw [satGraph,valPair] at pass
  intro c r i z hi e
  change Runs (B.Raw.verify B.embedding) (pair (num (tapeCode p)) (num a.code)) (num 1) at pass
  rw [e] at pass
  have got := Scan.verify hi pass
  exact ⟨got.1,.inl got.2⟩

private theorem rigidValue (ρ : Fin n → M) (r : Registers n) {a : X}
    (h : a.rigid = true) : val ρ (expr r a) = num (a.eval 0).code := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg _ ih | all _ _ ih =>
    simp only [expr,X.eval,Fm.code,B.node,encList,id_eq,numCons,nodeT,listT,valPair,ih h]
    <;> rfl
  | imp _ _ i j =>
    rw [X.rigid,Bool.and_eq_true] at h
    simp only [expr,X.eval,Fm.code,B.node,encList,id_eq,numCons,nodeT,listT,valPair,i h.1,j h.2]
    <;> rfl

private theorem differentRule {k : Nat} (ne : k ≠ 0) (q x y z p c : M) :
    Source (row q (three k x y z) p) c := by
  intro a b i v hi h
  have e := (pair_inj (pair_inj (pair_inj (pair_inj h).1).2).2).1
  exact ((sound (A.Outer.neNum ne) (M := M) Fin.elim0) (pair_inj e).1).elim

private theorem differentOrigin {k : Nat} (large : 7 ≤ k) (q x p c : M) :
    Source (row q (one 0 (pair (num k) x)) p) c := by
  intro a b i v hi h
  have e := (pair_inj (pair_inj (pair_inj (pair_inj h).1).2).2).1
  have t := (pair_inj (pair_inj e).2).1
  have eq : num k = i := (pair_inj t).1
  rw [← eq] at hi
  exact (Nat.not_lt.mpr large (num_lt.mp hi)).elim

private def Shape (x : M) : Prop :=
  ∀ d w l q : M, x = recCode d w l q → Source d q

private def Gives (K : Type) [Ops K] (c : Clause) : Prop :=
  ∀ ρ : Fin c.arity → K, Shape (val ρ c.head)

private theorem verifiedShape (ρ : Fin n → M) (p : RecT n) (a : Term n)
    (ht : Source (val ρ p.tape) (val ρ a)) : Shape (val ρ (verified p a)) := by
  intro d w l q h
  change recCode (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a) = recCode d w l q at h
  have e : val ρ p.tape = d := (pair_inj (pair_inj h).2).1
  have f : val ρ a = q :=
    (pair_inj (pair_inj (pair_inj (pair_inj (pair_inj h).2).2).2).2).1
  rw [← e,← f]
  exact ht

private theorem startGives (v : Nat) (hv : v ≤ 1) : Gives M (startClause v) := by
  intro ρ
  change Fin 0 → M at ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := expr Circuit.regs (X.imp (X.num v) (X.natAt v))
  change Shape (val ρ ((verified (Circuit.old v) a).sub σ))
  rw [sub_verified]
  refine verifiedShape ρ ((Circuit.old v).sub σ) (a.sub σ) ?_
  have ht := checkedTape (M := M) (inv_all 1 v hv)
  have out : val ρ (a.sub σ) = num ((Fm.imp (nm 1 v) (X.natFm v)).code) := by
    have he : val ρ (a.sub σ) = num ((a.sub σ).eval Laver.Arith.empty) :=
      sound (A.Outer.norm (a.sub σ)) ρ
    rw [he,Term.eval_sub]
    exact congrArg (fun i => (num i : M))
      (expr_eval (Circuit.regs_codes 0) (X.imp (X.num v) (X.natAt v)))
  rw [out]
  have casesV : v = 0 ∨ v = 1 := by omega
  rcases casesV with rfl|rfl <;> exact ht

private theorem modusGives : Gives M modus := by
  intro ρ
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, nodeT 3 [.var 6, .var 7]⟩
  let u : RecT 8 := ⟨.var 3, .var 4, .var 5, .var 6⟩
  exact verifiedShape ρ (mpT p u (.var 6) (.var 7)) (.var 7)
    (differentRule (k := 1) (by decide) (ρ 7) (ρ 5) (num 0) (ρ 6)
      (add (ρ 3) (mul (ρ 4) (ρ 0))) (ρ 7))

private theorem genGives (x : Nat) : Gives M («generalize» x) := by
  intro ρ
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let a : Term 4 := nodeT 4 [.num x, .var 3]
  exact verifiedShape ρ (genT x (.var 3) p) a
    (differentRule (k := 2) (by decide) (val ρ a) (num 0) (num x) (ρ 3) (ρ 0) (val ρ a))

private theorem leafGives (p : Plan) (a : X)
    (ht : ∀ ρ : Fin 9 → M, Source (val ρ (emit Circuit.regs p).tape)
      (val ρ (expr Circuit.regs a))) :
    Gives M (leaf p a) :=
  fun ρ => verifiedShape ρ (emit Circuit.regs p) (expr Circuit.regs a) (ht ρ)

private theorem atRule {o a : M} (g : Built o a) :
    Source (row a (one 0 o) (num 0)) a := by
  intro c p i z _ h
  have e := (pair_inj (pair_inj h).1).2
  have r := (pair_inj (pair_inj e).2).1
  have ho : o = pair i z := (pair_inj (pair_inj r).2).1
  exact ⟨(pair_inj e).1,.inr (ho ▸ g)⟩

private theorem libraryGives {u : Bool} {p : Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, Gives M c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modusGives
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library, List.mem_cons] at hc
    rcases hc with rfl|h
    · exact genGives x
    · exact i _ h
  | const h fixed =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    rw [rigidValue ρ Circuit.regs fixed]
    exact checkedTape h
  | selfInst x a =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact atRule (Built.selfInst (num x) (val ρ (expr Circuit.regs a)))
  | k a b =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact atRule (Built.k (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)))
  | s a b c =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact atRule (Built.s (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b))
      (val ρ (expr Circuit.regs c)))
  | c a b =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact atRule (Built.contra (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)))
  | dist x a b fresh =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    exact atRule (Built.dist ρ x a b fresh)

private theorem ticketShape (ρ : Fin n → M) (i a b : Term n) :
    Shape (val ρ (ticket i a b)) := by
  intro d w l q h
  change pair (num 1) (val ρ (listT [i,a,b])) = recCode d w l q at h
  exact (oneNe (pair_inj h).1).elim

private theorem directGives (e : Unary) : Gives M (direct e) := by
  intro ρ
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  exact verifiedShape ρ (singleT (nodeT 8 [.var 0]) a) a
    (differentOrigin (k := 8) (by decide) (val ρ a) (pair (ρ 0) (num 0)) (num 0) (val ρ a))

private theorem extraGives (e : Unary) : Gives M (extra e) := by
  intro ρ
  change Fin 9 → M at ρ
  let a := expr Circuit.regs (X.two e)
  exact verifiedShape ρ (Circuit.schemeT e) a
    (differentOrigin (k := 8) (by decide) (val ρ a)
      (pair (add (add (ρ 0) (num 1)) (num 2)) (num 0)) (num 0) (val ρ a))

private theorem fixedGives (c : Clause) (hc : c ∈ fixedRules) : Gives M c := by
  simp only [fixedRules, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact directGives _
  · intro ρ
    exact ticketShape ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
  · intro ρ
    change Fin 3 → M at ρ
    exact ticketShape ρ (Laver.Arith.next (.var 0))
      (packT 1 (.var 2) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code))
  · exact startGives 0 (by decide)
  · exact startGives 1 (by decide)
  · exact extraGives _
  · exact modusGives
  · exact libraryGives (stepBlock 0 (by decide)).typed _ h
  · exact libraryGives (stepBlock 1 (by decide)).typed _ h
  · exact libraryGives (condBlock embedding sigmaHat).typed _ h

-- The complement argument of B.Classify is local to that file.
-- Keep the equality of the entire forced atom before inspecting its head.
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

theorem fixedSource (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) : Source (val ρ d) (val ρ q) := by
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
  exact fixedGives (M := M) c hc γ _ w l _ (eq.trans he)

/-- All channels of the actual checker. The same suffix and the same
conclusion are used throughout, including at a nonstandard index. -/
theorem source (ρ : Fin 8 → M) (h : sat ρ (prfAt (.var 1) (.var 0))) :
    Source (ρ 1) (ρ 0) := by
  rw [prfAt,satUnion,satUnion] at h
  rcases h with hs|hf|hp
  · intro q p i z hi e
    rw [satGraph,valPair] at hs
    change Runs (B.Raw.verify B.embedding) (pair (ρ 1) (ρ 0)) (num 1) at hs
    rw [e] at hs
    have got := Scan.verify hi hs
    exact ⟨got.1,.inl got.2⟩
  · exact fixedSource ρ (.var 1) (.var 0) hf
  · intro q p i z _ e
    exact (L1.ZFStep.noSplice ρ q (pair i z) p e hp).elim

#print axioms source
end LTF.LA2.Catalogue
