import LTF.RULES.SameTrialLower

/-! Retain the actual suffix cost while interpreting a checked line.
The public arithmetic output still has the original seven slots, and
the terminal replay substitutes the original host d for the cost.
No new trial, count, checker, or semantic validity premise is inserted. -/
namespace LTF.RULES.SameTrial.Priced
open Laver.Arith LTF.A.Model
open LTF.F.Internal
open LTF.I

/-- Input slots are n,q,z,r,i,d,a,b. The output slots are
q,z,r,i,d,a,b, and the cost is the original host d. -/
def output (predicate : Form 8) : Form 7 :=
  predicate.sub (Fin.cases (.var 4) (fun j => .var j))

/-- Under the line quantifier the slots are q,t,z,r,i,d,a,b. -/
def atLine (predicate : Form 8) : Form 8 :=
  predicate.sub (Fin.cases (.var 1)
    (Fin.cases (.var 0) (fun j => .var j.succ.succ)))

/-- Unlike the unpriced line formula, this keeps the current suffix t
as the first semantic argument. -/
def valid (predicate : Form 8) : Form 7 :=
  .imp Lines.suffix
    (.all (.imp (B.prfAt (.var 1) (.var 0)) (atLine predicate)))

variable {M : Type} [Ops M]

theorem outputAt (predicate : Form 8) (ρ : Fin 6 → M) (q : M) :
    sat (ext q ρ) (output predicate) ↔
      sat (ext (ρ 3) (ext q ρ)) predicate := by
  rw [output,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ predicate)
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem atLineAt (predicate : Form 8) (ρ : Fin 6 → M) (t q : M) :
    sat (ext q (ext t ρ)) (atLine predicate) ↔
      sat (ext t (ext q ρ)) predicate := by
  rw [atLine,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ predicate)
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  exact Fin.cases rfl (fun _ => rfl) i

private theorem unlift (D : Triple) (ρ : Fin 6 → M)
    (a : sat ρ D.accepted.lift.lift.lift) :
    sat (fun i : Fin 3 => ρ i.succ.succ.succ) D.checked := by
  simp only [Form.lift,sat_sub,Triple.accepted,sat_and] at a
  exact a.2

/-- The backend is kept abstract during replay, so this proof does not
normalize the closed Horn checker or a grounded tape numeral. -/
private theorem replay (D : Triple) (K : A.Outer.Backend)
    (checking : Form 8) (checker : Form 2) (predicate : Form 8)
    (good : Form 7) (goal : Form 6) (ρ : Fin 6 → M) [IsPA M]
    (hd : D.checked = A.Outer.checked K (.var 2) (.var 1) (.var 0))
    (hk : K.prfTE = checker)
    (hg : good = .imp Lines.suffix
      (.all (.imp checking (atLine predicate))))
    (he : goal = .ex (.ex
      (.and (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1))
        (.and (A.Outer.bin K.translate (.var 1) (.var 0))
          (skip (output predicate))))))
    (hp : ∀ e : Fin 8 → M, sat e checking ↔
      sat (ext (val e (.var 1)) (ext (val e (.var 0)) Fin.elim0)) checker)
    (h : sat ρ (.all good)) (a : sat ρ D.accepted.lift.lift.lift) :
    sat ρ goal := by
  have accepted := unlift D ρ a
  rw [hd] at accepted
  rw [hg] at h
  rw [he]
  simp only [A.Outer.checked,hk,sat_ex,sat_and,A.Outer.instanceGraph,
    Lines.ternary,Lines.binary,val_lift,val,sat_skip] at accepted ⊢
  obtain ⟨u,q,inst,tr,chk⟩ := accepted
  have same : sat (ext (ρ 3) ρ) Lines.suffix := by
    rw [Lines.suffix,sat_ex]
    exact ⟨num 0,(sat_suffix ..).mpr (drops_start _)⟩
  have here : sat (ext q (ext (ρ 3) ρ)) (atLine predicate) :=
    h (ρ 3) same q ((hp (ext q (ext (ρ 3) ρ))).mpr chk)
  exact ⟨u,q,inst,tr,(outputAt predicate ρ q).mpr
    ((atLineAt predicate ρ (ρ 3) q).mp here)⟩

/-- The original accepted translation and the original host are replayed.
This is the adapter consumed by SameTrial.lower once the common
cost-indexed predicate and its priced line interpretation are built. -/
theorem concludeAt {Γ : Context 6} {predicate : Form 8}
    (accepted : Proof Γ I.datum.accepted.lift.lift.lift)
    (lines : Proof Γ (.all (valid predicate))) :
    Proof Γ (Lines.interpreted (output predicate)) := by
  apply I.consequence
  intro N _ _ ρ ctx
  exact replay I.datum I.fixedBackend (B.prfAt (.var 1) (.var 0))
    B.prfTE predicate (valid predicate) (Lines.interpreted (output predicate))
    ρ rfl rfl rfl rfl (fun e => Lines.prf e (.var 1) (.var 0))
    (soundCtx lines ρ ctx) (soundCtx accepted ρ ctx)

#print axioms outputAt
#print axioms atLineAt
#print axioms concludeAt
end LTF.RULES.SameTrial.Priced
