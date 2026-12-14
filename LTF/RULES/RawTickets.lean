import LTF.RULES.RawTemplates
import LTF.I.HornUnpack
import LTF.LA2.Catalogue

/-! The actual fixed Horn catalogue certifies the two raw numeral
registers. All other rule heads are proof records and cannot introduce
an untyped numeral ticket. This invariant keeps the real ticket premise
needed before compiler freshness can be transferred to raw formulas. -/
namespace LTF.RULES.RawTickets
open Laver.Arith (Term)
open LTF.A.Model LTF.H6
open LTF.B LTF.B.HeadCheck LTF.B.Internal LTF.B.Internal.Replay
open LTF.I.Translate
open RawTemplates
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def Good (r : M) :=
  ∀ k a b, r = three 1 k a b → Named (num 0) a ∧ Named (num 1) b

theorem defined : Definable (Good (M := M)) := by
  unfold Definable Good three
  repeat' first
    | apply app₁ (namedDefined (num 0))
    | apply app₁ (namedDefined (num 1))
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem zero : Good (num 0 : M) := by
  intro k a b equal
  exact (nonzero _ _ equal.symm).elim

theorem record (d w l q : M) : Good (recCode d w l q) := by
  intro k a b equal
  have clash : (0 : Nat) = 1 := num_inj.mp (pair_inj equal).1
  cases clash

theorem recordValue (ρ : Fin n → M) (p : RecT n) (a : Term n) :
    Good (val ρ (verified p a)) :=
  record (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a)

theorem introTicket (k a b : M) (left : Named (num 0) a) (right : Named (num 1) b) :
    Good (three 1 k a b) := by
  intro j c d equal
  have fields := (pair_inj (pair_inj equal).2).2
  have atA : a = c := (pair_inj fields).1
  have atB : b = d := (pair_inj (pair_inj fields).2).1
  subst c d
  exact ⟨left,right⟩

theorem seed : PAInd.Stable (Good (M := M)) seedNum := by
  intro ρ _ _
  exact introTicket (num 0) _ _
    (literalNamed (nm 0 0) 0 (fun v h => nm_free 0 0 v h))
    (literalNamed (nm 0 1) 1 (fun v h => nm_free 0 1 v h))

theorem step : PAInd.Stable (Good (M := M)) stepNum := by
  intro ρ source _
  change Fin 3 → M at ρ
  obtain ⟨left,right⟩ := source (ρ 0) (ρ 1) (ρ 2) rfl
  change Good (three 1 (S (ρ 0))
    (packed (num 1) (ρ 2) (num (succAt 1 0).code))
    (packed (num 0) (ρ 1) (num (succAt 0 1).code)))
  exact introTicket _ _ _ (packNamed 0 1 right) (packNamed 1 0 left)

private theorem atModus : PAInd.Stable (Good (M := M)) modus := by
  intro ρ _ _
  let a : Term 8 := .var 6
  let b : Term 8 := .var 7
  let p : RecT 8 := ⟨.var 0,.var 1,.var 2,nodeT 3 [a,b]⟩
  let q : RecT 8 := ⟨.var 3,.var 4,.var 5,a⟩
  exact recordValue ρ (mpT p q a b) b

private theorem atGeneralize (x : Nat) :
    PAInd.Stable (Good (M := M)) (B.Internal.«generalize» x) := by
  intro ρ _ _
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0,.var 1,.var 2,.var 3⟩
  exact recordValue ρ (genT x (.var 3) p) (nodeT 4 [.num x,.var 3])

private theorem atLeaf (p : Plan) (a : X) :
    PAInd.Stable (Good (M := M)) (leaf p a) := by
  intro ρ _ _
  exact recordValue ρ (emit Circuit.regs p) (expr Circuit.regs a)

private theorem atLibrary {use : Bool} {p : Plan} {a : X}
    (typed : Typed use p a) :
    ∀ C ∈ library p a, PAInd.Stable (Good (M := M)) C := by
  induction typed with
  | old => simp [library]
  | mp _ _ ih jh =>
    intro C member
    rw [library,List.mem_cons,List.mem_append] at member
    rcases member with rfl | left | right
    · exact atModus
    · exact ih C left
    · exact jh C right
  | gen x _ ih =>
    intro C member
    rw [library,List.mem_cons] at member
    rcases member with rfl | old
    · exact atGeneralize x
    · exact ih C old
  | _ =>
    simp only [library,List.forall_mem_singleton]
    exact atLeaf _ _

private theorem atStart (v : Nat) :
    PAInd.Stable (Good (M := M)) (startClause v) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  change Good (val ρ ((verified (Circuit.old v)
    (expr Circuit.regs (X.imp (X.num v) (X.natAt v)))).sub (Trace.first machine)))
  rw [sub_verified]
  exact recordValue ρ _ _

theorem fixed (C : Clause) (member : C ∈ fixedRules) :
    PAInd.Stable (Good (M := M)) C := by
  simp only [fixedRules,List.mem_cons,List.mem_append] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | left | middle | right
  · intro ρ _ _
    change Fin 3 → M at ρ
    exact recordValue ρ
      (singleT (nodeT 8 [.var 0]) (packT 0 (.var 1) (.num embedding.body.code)))
      (packT 0 (.var 1) (.num embedding.body.code))
  · exact seed
  · exact step
  · exact atStart 0
  · exact atStart 1
  · intro ρ _ _
    exact recordValue ρ (Circuit.schemeT embedding) (expr Circuit.regs (X.two embedding))
  · exact atModus
  · exact atLibrary (stepBlock 0 (by decide)).typed C left
  · exact atLibrary (stepBlock 1 (by decide)).typed C middle
  · exact atLibrary (condBlock embedding sigmaHat).typed C right

theorem ticketNamed (ρ : Fin n → M) (k a b : Term n)
    (source : sat ρ (Horn.prov fixedRules (ticket k a b))) :
    Named (num 0) (val ρ a) ∧ Named (num 1) (val ρ b) :=
  (PAInd.horn defined zero fixed ρ (ticket k a b) source)
    (val ρ k) (val ρ a) (val ρ b) rfl

theorem circuitNamed (ρ : Fin 9 → M)
    (source : PAInd.Derived fixedRules (val ρ numbers)) :
    ∀ v : Nat, Named (num v) (val ρ (Circuit.num v)) := by
  have given : sat ρ (Horn.prov fixedRules numbers) :=
    (PAInd.satDerived ρ fixedRules numbers).mpr source
  obtain ⟨left,right⟩ := ticketNamed ρ (.var 0) (.var 1) (.var 2) given
  intro v
  have previous : Named (num (1-v)) (val ρ (Circuit.prev (1-v))) := by
    have casesPrev : 1-v = 0 ∨ 1-v = 1 := by omega
    rcases casesPrev with equal | equal
    · simpa only [equal,Circuit.prev,↓reduceIte,val] using left
    · simpa only [equal,Circuit.prev,Nat.one_ne_zero,↓reduceIte,val] using right
  change Named (num v) (val ρ (packT (1-v)
    (Circuit.prev (1-v)) (.num (succAt (1-v) v).code)))
  rw [valPack]
  exact packNamed v (1-v) previous

theorem compiledFacts (ρ : Fin 9 → M)
    (source : PAInd.Derived fixedRules (val ρ numbers)) (a : X) :
    LA2.Checker.WF (val ρ (expr Circuit.regs a)) ∧
    ∀ x : Nat, a.occurs x = false →
      LA2.Checker.Absent (num x) (val ρ (expr Circuit.regs a)) :=
  exprFacts ρ Circuit.regs (circuitNamed ρ source) a

#print axioms fixed
#print axioms ticketNamed
#print axioms compiledFacts
end LTF.RULES.RawTickets
