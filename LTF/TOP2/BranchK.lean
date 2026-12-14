import LTF.TOP2.BranchCommon

/-!
# Reading the common root at the original K

The additional root asks for all choices of slot zero. Thus its
address is computed with the zero environment, while the selected
witnesses retain the value of the original term for K. Its positive
bit, the transitive-cover sentence, extensionality and the original
signed tests must all occur on one program. No implication between
decisions of different programs is used.
-/
namespace LTF.TOP2.Branch.Common
open Laver.Arith LTF.A.Model
open LTF.B (Fm ZAx)
open LTF.B.Fm (setAt)
open Compile (eval checkAnd)
open Bill (program origin evidence collect atAffirm)
open LTF.L1
open LTF.L1.Rows (env)
variable {M : Type} [Ops M] [IsPA M]

def request : Fm := .all 0 goal

def seed (κ : Term 8) : Nat → Term 8 := setAt (fun _ => .num 0) 0 κ

theorem retains (κ : Term 8) : terms (seed κ) 0 = κ := by
  rw [first]
  rfl

private theorem atSeed (κ : Term 8) (ρ : Fin 8 → M) :
    eval (seed κ) ρ = setAt origin 0 (val ρ κ) := by
  funext i
  by_cases e : i = 0
  · simp only [eval,seed,setAt,if_pos e]
  simp only [eval,seed,setAt,if_neg e] <;> rfl

/-- The signed and positive observations are extracted together.
Only after this extraction is the universal applied to the actual
value of the original term. -/
theorem atProgram (zs : List ZAx) (ps fs : List Fm) (κ : Term 8) (ρ : Fin 8 → M)
    (asked : request ∈ fs) (cofinal : Late (check (program zs ps fs) ρ)) :
    Traced (signal (readF (program zs ps fs)) ρ)
      (Picks.Has Equalities (eval (seed κ) ρ) goal) := by
  let v := signal (readF (program zs ps fs)) ρ
  have a : Traced v (Picks.Has Equalities origin (.all 0 goal)) := by
    have e : v = Read (check (program zs ps fs) ρ) :=
      funext (fun i => propext (atRead _ ρ i))
    rw [e]
    apply Traced.ofLate cofinal (LabelProfiles.binary _ ρ)
    intro k u h
    rw [program,checkAnd,atAffirm] at h
    exact ⟨(evidence zs (fs ++ ps) ρ h.1).1,h.2 request asked⟩
  have observed := ((Picks.signed a).all origin).mp (Picks.observed a) (val ρ κ)
  rw [atSeed]
  have extra := Picks.appendHit (p := goal) (θ := setAt origin 0 (val ρ κ)) a
    (fun _ _ d => d.2.1.1) observed
  exact extra.map (fun _ _ d => ⟨d.1.1,d.2⟩)

/-- This is the literal cover sentence. Its bound variables have
the order used by the graded transitive-cover test. -/
def shelter : Fm :=
  .all 0 (B.ZFHelpers.exF 1 (B.ZFHelpers.andF (.mem 0 1)
    (.all 2 (.all 3 (.imp (B.ZFHelpers.andF (.mem 2 1) (.mem 3 2)) (.mem 3 1))))))

private theorem readShelter {v : M → Prop} (t : Traced v Equalities)
    (s : Traced v (Positive origin shelter)) (x : Equalities.World t) :
    ∃ a, Equalities.mem t x a ∧ G.Closed (Equalities.mem t) a := by
  have e := (Equalities.atoms t).positive s x
  simp only [B.holds_exF,B.holds_andF,LTF.B.Fm.Holds] at e
  obtain ⟨a,h,f⟩ := e
  exact ⟨a,h,fun y hy z hz => f y z ⟨hy,hz⟩⟩

variable {Γ : Context 8} (zs : List ZAx) (ps fs : List Fm)

def signalTest := readF (program zs (tests ps) fs)

def Cofinal (Γ : Context 8) :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 8 → N), SatCtx ρ Γ →
    Late (check (program zs (tests ps) fs) ρ)

theorem rootAt (κ : Term 8) (asked : request ∈ fs) (paid : Cofinal zs ps fs Γ) :
    Root (signalTest zs ps fs) (seed κ) Γ :=
  fun N _ _ ρ ctx => atProgram zs (tests ps) fs κ ρ asked (paid N ρ ctx)

theorem supplyAt (extensional : ZAx.ext ∈ zs) (roof : shelter ∈ fs)
    (paid : Cofinal zs ps fs Γ) :
    Supply (signalTest zs ps fs) Γ zs ps := by
  intro N _ _ ρ ctx
  obtain ⟨cert,extra⟩ := collect zs (tests ps) fs ρ (paid N ρ ctx)
  have t : Traced (signal (signalTest zs ps fs) ρ) Equalities :=
    cert.map (fun _ _ d => d.1)
  refine ⟨t,cert,?_,readShelter t (extra shelter roof)⟩
  intro x y h
  have f := Bill.valid zs (tests ps) cert t extensional (fun _ => x) x y
  simp [LTF.B.Fm.Holds,B.holds_iffF,setAt] at f
  exact f h

/-- The final test is at the original arity. The action on the
quotient is chosen before any internal width is decoded. -/
theorem fromProgram (ss rs : List Fm) (κ : Term 8)
    (contains : ∀ z ∈ Bill.entries (Bill.queries (Bill.flatten :: ss)) (Bill.products rs), z ∈ zs)
    (extensional : ZAx.ext ∈ zs) (roof : shelter ∈ fs) (asked : request ∈ fs)
    (paid : Cofinal zs ps fs Γ)
    (motion : ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 14 → N),
      SatCtx σ (chosen (seed κ) Γ) →
      ∀ t : Traced (signal (signalTest zs ps fs) (env 6 σ)) Equalities,
        Traced (signal (signalTest zs ps fs) (env 6 σ)) (Ranks (names σ)) →
          ∃ h, RangeCut.Motion (Equalities.mem t)
            (Equalities.obj t (names σ 3)) (Equalities.obj t (names σ 4)) h) :
    Interface.Components (display (signalTest zs ps fs) (seed κ)) (chosen (seed κ) Γ) :=
  components ss rs ps zs contains (rootAt zs ps fs κ asked paid)
    (supplyAt zs ps fs extensional roof paid) motion

#print axioms retains
#print axioms atProgram
#print axioms rootAt
#print axioms supplyAt
#print axioms fromProgram
end LTF.TOP2.Branch.Common
