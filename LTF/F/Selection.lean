import LTF.F.Valuation

/-! Total, least-code selector for scheduled searches. If there is no
candidate, the negative branch does not require any decision procedure. -/
namespace LTF.F.Internal.Selection
open Laver.Arith

variable {n : Nat} {Γ : Context n}

/-- Candidate predicate with a vacuous branch on an unsuccessful search.
The predicate may contain the unbounded liveness quantifiers. -/
def candidate (p : Form (n+1)) : Form (n+1) := .imp (Form.ex p).lift p
def item (p : Form (n+1)) : Form (n+1) := Code.first (candidate p)

theorem total (p : Form (n+1)) : Proof Γ (.ex (candidate p)) := by
  let bad := Form.all (.neg (candidate p))
  have never := Proof.here bad Γ
  have none : Proof (bad :: Γ) (.all (.neg p)) := by
    apply Proof.gen
    apply Proof.negI (q := candidate p)
    · exact .intro ((Proof.here p _).more _)
    · exact never.fresh.more _
  have every : Proof (bad :: Γ) (.all (candidate p)) := by
    apply Proof.gen
    apply Proof.intro
    apply Proof.reductio (q := (Form.all (.neg p)).lift)
    · exact ((Triple.Component.up none).more _).more _
    · exact (Proof.here (Form.ex p).lift _).more _
  exact .negI (every.spec (.num 0)) (never.spec (.num 0))

theorem items (A : OrderRules) (p : Form (n+2)) :
    Proof Γ (.all (.ex (item p))) :=
  .gen ((Code.minimum A (candidate p)).mp (total p))

/-- If any acceptable extension exists, the selection is an actual
extension. Its minimality is in the original order on codes. -/
theorem success {Δ : Context (n+1)} (p : Form (n+1))
    (h : Proof Δ (item p)) (e : Proof Δ (Form.ex p).lift) :
    Proof Δ (Code.first p) := by
  refine Proof.pair (h.fst.mp e) ?_
  apply Proof.gen
  apply Proof.intro
  have no := (h.snd.fresh.more (.lt (.var 0) (.var 1))).mp (.here _ _)
  apply Proof.negI (q := skip (candidate p))
  · exact .intro ((Proof.here (skip p) _).more _)
  · exact no.more _

theorem noneIfMissed {Δ : Context (n+1)} (p : Form (n+1))
    (h : Proof Δ (item p)) (miss : Proof Δ (.neg p)) :
    Proof Δ (.neg (Form.ex p).lift) :=
  .negI ((h.fst.more _).mp (.here _ _)) (miss.more _)

#check items
#check success
#print axioms total
#print axioms items
#print axioms success
#print axioms noneIfMissed
end LTF.F.Internal.Selection
