import LTF.LA6.Defs
import LTF.A.SubInterpret

/-! Open exactly the slots used in the fixed block. In particular the
trial test under the hidden names quantifier has the same five arguments
in the parent, in the number predicate and in the child. -/
namespace LTF.LA6
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.F.Internal
open LTF.F.Joint.Decode (coordinate emptyEq)
open LaverReflection (slot inc plus someF both each arr eqn)
set_option maxRecDepth 2048
set_option maxHeartbeats 240000
set_option pp.proofs false

variable {M : Type} [Ops M] {n : Nat}

private theorem provAt (ρ : Fin n → M) (k c d p : Term n) :
    sat ρ (B.Internal.Horn.prov I.Translate.program (B.Internal.nodeT 5 [k,c,d,p])) ↔
      Prov (val ρ k) (val ρ c) (val ρ d) (val ρ p) := by
  let σ : Laver.Arith.Sub 4 n := Fin.cases k (Fin.cases c (Fin.cases d (Fin.cases p Fin.elim0)))
  have h := sat_sub ρ σ (B.Internal.Horn.prov I.Translate.program
    (B.Internal.nodeT 5 [.var 0,.var 1,.var 2,.var 3]))
  rw [B.Internal.Horn.sub_prov] at h
  have e : (fun i => val ρ (σ i)) =
      ext (val ρ k) (ext (val ρ c) (ext (val ρ d) (ext (val ρ p) Fin.elim0))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e] at h
  exact h

def clock := inc (plus (slot 0) (slot 1))

def TrialAt (ρ : Fin 5 → M) (u : M) :=
  sat (ext u (ext (S (add (ρ 4) (ρ 3))) (ext (ρ 2) (ext (ρ 3) (ext (ρ 4) Fin.elim0)))))
    I.datum.trial

private def trialArgs (n : Nat) : Laver.Arith.Sub 5 (n+1) :=
  Fin.cases (slot n (n+1)) (Fin.cases (clock (n+1))
    (fun i : Fin 3 => slot (2-i.val) (n+1)))

private theorem namesAt (ρ : Fin 5 → M) (σ : Fin n → M) (P : Signs.World → LaverReflection.F)
    (eq : ∀ u : M, (fun j : Fin 5 => val (ext u σ)
      (trialArgs n j)) =
      ext u (ext (S (add (ρ 4) (ρ 3))) (ext (ρ 2) (ext (ρ 3) (ext (ρ 4) Fin.elim0))))) :
    sat σ (Signs.onNames P n) ↔
      ∀ u, TrialAt ρ u → sat (ext u σ) (P (Signs.bottom (slot n) clock) (n+1)) := by
  rw [Signs.onNames,each,sat]
  apply forall_congr'
  intro u
  rw [arr,sat]
  have trial : sat (ext u σ) (I.datum.trial.sub (trialArgs n)) ↔ TrialAt ρ u := by
    rw [sat_sub,eq u] <;> rfl
  exact imp_congr trial Iff.rfl

def positiveAt (e : LaverReflection.T) (w : Signs.World) : LaverReflection.F :=
  someF fun v => both (Signs.binds e (slot 9) v)
    (both (Signs.assignment w v) (Signs.positive w (slot 10) v))

def Names (ρ : Fin 5 → M) (e k b c d p : M) :=
  ∀ u, TrialAt ρ u → sat (ext u (ext p (ext d (ext c (ext b (ext e (ext k ρ)))))))
    (positiveAt (slot 6) (Signs.bottom (slot 11) clock) 12)

def InstanceAt (ρ : Fin 5 → M) (b : M) :=
  sat (ext b ρ) (A.Outer.instanceGraph (.var 5) (.var 4) (.var 0))

def State (ρ : Fin 5 → M) (e k : M) :=
  ∃ b c d p, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧ ρ 1 = add k d ∧
    Prov k c d p ∧ Names ρ e k b c d p

variable [IsPA M]

theorem stateAt (ρ : Fin 5 → M) (e k : M) :
    sat (ext e (ext k ρ)) block.continuation ↔ State ρ e k := by
  change sat _ (Signs.residual (slot 6) (slot 5) (slot 3) false 7) ↔ _
  simp only [Signs.residual,someF,both,eqn,sat_ex,sat_and, Bool.false_eq_true, ↓reduceIte,
    sat_instanceGraph,provAt]
  unfold State
  apply exists_congr
  intro b
  apply exists_congr
  intro c
  apply exists_congr
  intro d
  apply exists_congr
  intro p
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · rw [InstanceAt,sat_instanceGraph] <;> rfl
  · refine namesAt ρ (ext p (ext d (ext c (ext b (ext e (ext k ρ))))))
      (positiveAt (slot 6)) ?_
    intro u
    repeat' first | apply coordinate | rfl | exact emptyEq

omit [IsPA M] in
private theorem numberAt (ρ : Fin 5 → M) (x v e k : M) (none : ∀ u, ¬ TrialAt ρ u) :
    sat (ext x (ext v (ext e (ext k ρ)))) block.number := by
  apply (namesAt ρ (ext x (ext v (ext e (ext k ρ))))
    (fun w => both (w.dom (slot 8)) (someF fun a =>
      both (Signs.value a (LaverReflection.N 0) (slot 8))
        (both (Signs.assignment w a)
          (Signs.positive w (LaverReflection.N (B.ArithGraph.natural (m := 1) 0).body.code) a))))
    (by
      intro u
      repeat' first | apply coordinate | rfl | exact emptyEq)).mpr
  exact fun u hu => (none u hu).elim

def fieldsAt (ρ : Fin 9 → M) : Fin 5 → M := fun i => val ρ (Block.fields i)

theorem parentAt (ρ : Fin 9 → M) (e k : M) :
    sat (ext e (ext k ρ)) (Chase.parentAt (Block.body block)) ↔
      State (fieldsAt ρ) e (S k) := by
  rw [Chase.parentAt,sat_sub,Block.body,sat_sub]
  refine Iff.trans ?_ (stateAt ..)
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ block.continuation)
  repeat' first | apply coordinate | rfl | exact emptyEq

theorem childAt (ρ : Fin 9 → M) (v e k : M) :
    sat (ext v (ext e (ext k ρ))) (Chase.childAt (Block.body block)) ↔
      State (fieldsAt ρ) v k := by
  rw [Chase.childAt,sat_sub,Block.body,sat_sub]
  refine Iff.trans ?_ (stateAt ..)
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ block.continuation)
  repeat' first | apply coordinate | rfl | exact emptyEq

omit [IsPA M] in
theorem domainAt (ρ : Fin 9 → M) (x e k : M) (none : ∀ u, ¬ TrialAt (fieldsAt ρ) u) :
    sat (ext (pair x e) (ext e (ext k ρ))) (Chase.child (Block.domain block)) := by
  rw [Chase.child,sat_ex]
  refine ⟨x,(sat_and ..).mpr ⟨rfl,?_⟩⟩
  rw [Block.domain,sat_sub]
  have eq : (fun i => val (ext x (ext (pair x e) (ext e (ext k ρ))))
      (Block.fields.up.up.up.up i)) =
      ext x (ext (pair x e) (ext e (ext k (fieldsAt ρ)))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq]
  exact numberAt _ _ _ _ _ none

end LTF.LA6
