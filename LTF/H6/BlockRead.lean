import LTF.H6.Fixed
import LTF.H6.Binding
import LTF.A.SubInterpret

/-! Adapt the slot calculations of LA6/Read to the new count and name world.
Open exactly the slots used in the fixed block. In particular the
trial test under the hidden names quantifier has the same five arguments
in the parent, in the number predicate and in the child. -/
namespace LTF.H6.Binders
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint.Signs (World)
open LTF.Endpoint.Signs (binds value assignment get)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (N no eitherF)
open LTF.F.Internal
open LTF.F.Joint.Decode (coordinate emptyEq)
open LaverReflection (slot inc plus someF both each arr eqn)
set_option maxRecDepth 2048
set_option pp.proofs false

variable {M : Type} [Ops M] {n : Nat}

theorem provAt (ρ : Fin n → M) (k c d p : Term n) :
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

def clock := plus (plus (slot 2) (N 323)) (plus (slot 0) (slot 1))

def TrialAt (ρ : Fin 5 → M) (u : M) :=
  sat (ext u (ext (add (add (ρ 2) (num 323)) (add (ρ 4) (ρ 3))) (ext (ρ 2) (ext (ρ 3) (ext (ρ 4) Fin.elim0)))))
    I.datum.trial

def trialArgs (n : Nat) : Laver.Arith.Sub 5 (n+1) :=
  Fin.cases (slot n (n+1)) (Fin.cases (clock (n+1))
    (fun i : Fin 3 => slot (2-i.val) (n+1)))

theorem namesAt (ρ : Fin 5 → M) (σ : Fin n → M) (P : World → LaverReflection.F)
    (eq : ∀ u : M, (fun j : Fin 5 => val (ext u σ)
      (trialArgs n j)) =
      ext u (ext (add (add (ρ 2) (num 323)) (add (ρ 4) (ρ 3))) (ext (ρ 2) (ext (ρ 3) (ext (ρ 4) Fin.elim0))))) :
    sat σ (Read.onNames P n) ↔
      ∀ u, TrialAt ρ u → sat (ext u σ) (P (worldAt (N 0)) (n+1)) := by
  rw [Read.onNames,each,sat]
  apply forall_congr'
  intro u
  rw [arr,sat]
  have trial : sat (ext u σ) (I.datum.trial.sub (trialArgs n)) ↔ TrialAt ρ u := by
    rw [sat_sub,eq u] <;> rfl
  exact imp_congr trial Iff.rfl

def evidence (e d p : LaverReflection.T) (w : World) : LaverReflection.F :=
  someF fun v => both (binds e d v)
    (both (assignment w v) (Read.positive p v))

def Across (ρ : Fin 5 → M) (P : Prop) := ∀ u, TrialAt ρ u → P

def InstanceAt (ρ : Fin 5 → M) (b : M) :=
  sat (ext b ρ) (A.Outer.instanceGraph (.var 5) (.var 4) (.var 0))

def State (ρ : Fin 5 → M) (e k : M) :=
  ∃ b c d p, InstanceAt ρ b ∧ b = pair (ρ 1) c ∧ ρ 1 = add k d ∧
    Prov k c d p ∧ Across ρ (Realizes e d p)

variable [IsPA M]

theorem evidenceAt (σ : Fin 12 → M) :
    sat σ (evidence (slot 6) (slot 9) (slot 10) (worldAt (N 0)) 12) ↔
      Realizes (σ 5) (σ 2) (σ 1) := by
  simp only [evidence,binds,assignment,worldAt,Diagonal.world,value,Endpoint.Signs.get,
    each,arr,eitherF,no,eqn,both,someF,sat_ex,sat_and,sat,sat_read,sat_suffix,
    Read.positive,Choice.sat_positive,Names.Code.sat_dom]
  <;> rfl

theorem stateAt (ρ : Fin 5 → M) (e k : M) :
    sat (ext e (ext k ρ)) block.continuation ↔ State ρ e k := by
  change sat _ (Read.residual (slot 6) (slot 5) (slot 3) false 7) ↔ _
  simp only [Read.residual,someF,both,eqn,sat_ex,sat_and, Bool.false_eq_true, ↓reduceIte,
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
  · have a := namesAt ρ (ext p (ext d (ext c (ext b (ext e (ext k ρ))))))
      (evidence (slot 6) (slot 9) (slot 10)) (by
        intro u
        repeat' first | apply coordinate | rfl | exact emptyEq)
    apply a.trans
    apply forall_congr'
    intro u
    exact imp_congr Iff.rfl (evidenceAt (ext u (ext p (ext d
      (ext c (ext b (ext e (ext k ρ))))))))

theorem numberBodyAt (σ : Fin 10 → M) :
    sat σ (both ((worldAt (N 0)).dom (slot 8)) (someF fun a =>
      both (value a (N 0) (slot 8))
        (both (assignment (worldAt (N 0)) a)
          (Read.positive (N (B.ArithGraph.natural (m := 1) 0).body.code) a))) 10) ↔
      Number (σ 1) := by
  simp only [assignment,worldAt,Diagonal.world,value,Endpoint.Signs.get,each,arr,eitherF,no,eqn,
    both,someF,sat_ex,sat_and,sat,sat_read,Read.positive,Choice.sat_positive,Names.Code.sat_dom]
  <;> rfl

theorem numberAt (ρ : Fin 5 → M) (x v e k : M) (ok : Across ρ (Number x)) :
    sat (ext x (ext v (ext e (ext k ρ)))) block.number := by
  apply (namesAt ρ (ext x (ext v (ext e (ext k ρ))))
    (fun w => both (w.dom (slot 8)) (someF fun a =>
      both (value a (N 0) (slot 8))
        (both (assignment w a)
          (Read.positive (N (B.ArithGraph.natural (m := 1) 0).body.code) a))))
    (by
      intro u
      repeat' first | apply coordinate | rfl | exact emptyEq)).mpr
  intro u hu
  exact (numberBodyAt (ext u (ext x (ext v (ext e (ext k ρ)))))).mpr (ok u hu)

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

theorem domainAt (ρ : Fin 9 → M) (x e k : M) (ok : Across (fieldsAt ρ) (Number x)) :
    sat (ext (pair x e) (ext e (ext k ρ))) (Chase.child (Block.domain block)) := by
  rw [Chase.child,sat_ex]
  refine ⟨x,(sat_and ..).mpr ⟨rfl,?_⟩⟩
  rw [Block.domain,sat_sub]
  have eq : (fun i => val (ext x (ext (pair x e) (ext e (ext k ρ))))
      (Block.fields.up.up.up.up i)) =
      ext x (ext (pair x e) (ext e (ext k (fieldsAt ρ)))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq]
  exact numberAt _ _ _ _ _ ok

end LTF.H6.Binders
