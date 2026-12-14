import LTF.RULES.RawTickets
import LTF.LA2.Catalogue

/-! Strengthened inversion keeps the actual numeral-ticket premise.
The WF and freshness facts for emitted register expressions are proved
from this premise in RawTickets, including nonstandard register codes.
The original raw checker and accepted-tape predicate are unchanged. -/
namespace LTF.RULES.RawCatalogue
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B
open LTF.B.HeadCheck
open LTF.B.Internal
open LTF.B.Internal.Replay
open LTF.LA2
open LTF.I.Translate

variable {M : Type} [Ops M] {n : Nat}


open Checker (arrow quant opposite)

/-- The emitted self and distribution rows retain internal WF and
actual absence, rather than only the template occurrence test. -/
inductive Built : M → M → Prop where
  | k (a b : M) :
      Built (H.pack 0 [a,b]) (arrow a (arrow b a))
  | s (a b c : M) :
      Built (H.pack 1 [a,b,c]) (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c)))
  | contra (a b : M) :
      Built (H.pack 2 [a,b]) (arrow (arrow (opposite b) (opposite a)) (arrow a b))
  | selfInst (x a : M) (formed : Checker.WF a) :
      Built (H.pack 3 [x,x,a]) (arrow (quant x a) a)
  | dist (x a b : M) (wa : Checker.WF a) (wb : Checker.WF b)
      (fresh : Checker.Absent x a) :
      Built (H.pack 4 [x,a,b])
        (arrow (quant x (arrow a b)) (arrow a (quant x b)))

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
  ∀ ρ : Fin c.arity → K,
    PAInd.Derived fixedRules (val ρ c.lhs) →
    PAInd.Derived fixedRules (val ρ c.rhs) → Shape (val ρ c.head)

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
  intro ρ _ _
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
  intro ρ _ _
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, nodeT 3 [.var 6, .var 7]⟩
  let u : RecT 8 := ⟨.var 3, .var 4, .var 5, .var 6⟩
  exact verifiedShape ρ (mpT p u (.var 6) (.var 7)) (.var 7)
    (differentRule (k := 1) (by decide) (ρ 7) (ρ 5) (num 0) (ρ 6)
      (add (ρ 3) (mul (ρ 4) (ρ 0))) (ρ 7))

private theorem genGives (x : Nat) : Gives M («generalize» x) := by
  intro ρ _ _
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let a : Term 4 := nodeT 4 [.num x, .var 3]
  exact verifiedShape ρ (genT x (.var 3) p) a
    (differentRule (k := 2) (by decide) (val ρ a) (num 0) (num x) (ρ 3) (ρ 0) (val ρ a))

private theorem leafGives (p : Plan) (a : X)
    (ht : ∀ ρ : Fin 9 → M, PAInd.Derived fixedRules (val ρ numbers) →
      Source (val ρ (emit Circuit.regs p).tape) (val ρ (expr Circuit.regs a))) :
    Gives M (leaf p a) :=
  fun ρ left _ => verifiedShape ρ (emit Circuit.regs p) (expr Circuit.regs a) (ht ρ left)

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
    intro ρ ticket
    rw [rigidValue ρ Circuit.regs fixed]
    exact checkedTape h
  | selfInst x a =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ ticket
    exact atRule (Built.selfInst (num x) (val ρ (expr Circuit.regs a))
      (RawTickets.compiledFacts ρ ticket a).1)
  | k a b =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ ticket
    exact atRule (Built.k (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)))
  | s a b c =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ ticket
    exact atRule (Built.s (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b))
      (val ρ (expr Circuit.regs c)))
  | c a b =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ ticket
    exact atRule (Built.contra (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)))
  | dist x a b fresh =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ ticket
    exact atRule (Built.dist (num x) (val ρ (expr Circuit.regs a))
      (val ρ (expr Circuit.regs b))
      (RawTickets.compiledFacts ρ ticket a).1
      (RawTickets.compiledFacts ρ ticket b).1
      ((RawTickets.compiledFacts ρ ticket a).2 x fresh))

private theorem ticketShape (ρ : Fin n → M) (i a b : Term n) :
    Shape (val ρ (ticket i a b)) := by
  intro d w l q h
  change pair (num 1) (val ρ (listT [i,a,b])) = recCode d w l q at h
  exact (oneNe (pair_inj h).1).elim

private theorem directGives (e : Unary) : Gives M (direct e) := by
  intro ρ _ _
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  exact verifiedShape ρ (singleT (nodeT 8 [.var 0]) a) a
    (differentOrigin (k := 8) (by decide) (val ρ a) (pair (ρ 0) (num 0)) (num 0) (val ρ a))

private theorem extraGives (e : Unary) : Gives M (extra e) := by
  intro ρ _ _
  change Fin 9 → M at ρ
  let a := expr Circuit.regs (X.two e)
  exact verifiedShape ρ (Circuit.schemeT e) a
    (differentOrigin (k := 8) (by decide) (val ρ a)
      (pair (add (add (ρ 0) (num 1)) (num 2)) (num 0)) (num 0) (val ρ a))

private theorem fixedGives (c : Clause) (hc : c ∈ fixedRules) : Gives M c := by
  simp only [fixedRules, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact directGives _
  · intro ρ _ _
    exact ticketShape ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
  · intro ρ _ _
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
  have actual := (PAInd.satDerived (ext l (ext w ρ)) fixedRules a).mp hl
  obtain ⟨c,hc,γ,eq,left,right⟩ := PAInd.unpack hn actual
  exact fixedGives (M := M) c hc γ left right _ w l _ (eq.trans he)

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

#print axioms fixedSource
#print axioms source
end LTF.RULES.RawCatalogue
