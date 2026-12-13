import LTF.H6.Retention
import LTF.H6.Assignment

/-! The zero projection compares the actual set-language clauses at
two arities. The suffix and the scheme parameter are removed *after*
selecting the checked conclusion. -/
namespace LTF.H6.Descent
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (slot N arr both no eqn each someF eitherF)

set_option maxRecDepth 4096

def D0 : Form 10 := Names.Code.domF (.var 0) (.var 1)
def R0 : Form 10 := Names.Code.memF (.var 0) (.var 1)

def bottom : Form 7 := Signs.holds (worldAt (N 0)) (slot 6) 7

variable {M : Type} [Ops M]

theorem domainAt (ρ : Fin 8 → M) (h : M) :
    cut D0 ρ h = fun x => Names.domain x h := by
  funext x
  exact propext (Names.Code.sat_dom (ext x (ext h ρ)) (.var 0) (.var 1))

theorem edgeAt (ρ : Fin 8 → M) : rel R0 ρ = Names.mem := by
  funext x y
  exact propext (Names.Code.sat_mem (ext x (ext y ρ)) (.var 0) (.var 1))

variable [IsPA M]

private theorem atomZero (σ : Fin 13 → M) :
    sat σ (Signs.atomic (worldAt (N 0)) (slot 10) (slot 11) (slot 12) 13) ↔
      Atom Names.mem (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.atomic,worldAt,Diagonal.world,Signs.value,Signs.get,Signs.hit,
    each,arr,eitherF,no,eqn,both,someF,LaverReflection.iffF,sat,sat_ex,sat_and,sat_iff,
    signAt,sat_read,Names.Code.sat_mem]
  <;> rfl

private theorem propZero (σ : Fin 13 → M) :
    sat σ (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      PropStep (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.propositional,Signs.hit,each,arr,no,eqn,both,
    LaverReflection.iffF,sat,sat_and,sat_iff,signAt]
  <;> rfl

private theorem bindZero (σ : Fin 13 → M) :
    sat σ (Signs.binder (worldAt (N 0)) (slot 8) (slot 9) (slot 10)
      (slot 11) (slot 12) 13) ↔
      BindStep (fun x => Names.domain x (num 0)) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.binder,worldAt,Diagonal.world,Signs.update,Signs.value,Signs.get,
    Signs.hit,LaverReflection.less,each,arr,eitherF,no,eqn,both,someF,sat,sat_ex,sat_and,
    signAt,sat_read,Names.Code.sat_dom]
  <;> rfl

theorem positiveZero (σ : Fin 8 → M) :
    sat σ (Signs.positive (worldAt (N 0)) (slot 6) (slot 7) 8) ↔
      Positive (fun x => Names.domain x (num 0)) Names.mem (σ 1) (σ 0) := by
  simp only [Signs.positive,each,arr,both,someF,Signs.hit,sat,sat_ex,sat_and,signAt]
  apply forall_congr'
  intro b
  apply exists_congr
  intro p
  apply exists_congr
  intro s
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro c
  apply forall_congr'
  intro v
  let η := ext v (ext c (ext s (ext p (ext b σ))))
  exact imp_congr Iff.rfl (and_congr (atomZero η)
    (and_congr (propZero η) (bindZero η)))

theorem bottomAt (σ : Fin 7 → M) :
    sat σ bottom ↔ ∀ e, Admits (fun x => Names.domain x (num 0)) e →
      Positive (fun x => Names.domain x (num 0)) Names.mem (σ 0) e := by
  rw [bottom,Signs.holds,each,sat]
  apply forall_congr'
  intro e
  rw [arr,sat,Assignment.assigned _ (N 0) (num 0) (fun _ _ => rfl),positiveZero]
  <;> rfl

/-- Both directions hold. The zero reading drops no checks on a
nonstandard suffix. -/
theorem agreement {Γ : Context 8} :
    Proof Γ (.iff ((ordinary D0 R0).inst (.num 0)) (I.Lines.valid bottom).lift) := by
  apply I.consequence
  intro N ops pa ρ _
  let σ : Fin 6 → N := fun i => ρ i.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split,sat_iff,sat_inst,ordinary,atSuffixAt,sat_lift,sat_lift,I.Lines.valid,sat,sat]
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro c
  rw [sat,I.Lines.prf,I.sat_skip,ordinaryAt,domainAt,edgeAt,bottomAt]
  <;> rfl

theorem zero {Γ : Context 8} :
    Proof Γ (.imp ((ordinary D0 R0).inst (.num 0)) (I.Lines.valid bottom).lift) :=
  agreement.fst

theorem grow0 {Γ : Context 8} : Proof Γ (growing D0) := by
  apply I.consequence
  intro N ops pa ρ _
  apply (growingAt _ _).mpr
  intro h x
  rw [domainAt,domainAt]
  exact Names.inc

theorem initial0 {Γ : Context 8} : Proof Γ (initial D0 R0) := by
  apply I.consequence
  intro N ops pa ρ _
  apply (initialAt _ _ _).mpr
  intro h x y
  rw [edgeAt,domainAt]
  exact fun e p => Names.initial p e

theorem guardedBack {Γ : Context 8} :
    Proof Γ (G.Derivation.backward (level D0 R0)) :=
  adjacent D0 R0 grow0 initial0

theorem back0 {Γ : Context 8} (retain : Proof Γ (.neg (escapeF D0 R0))) :
    Proof Γ (G.Derivation.backward (ordinary D0 R0)) :=
  back D0 R0 grow0 initial0 retain

#print axioms zero
#print axioms guardedBack
#print axioms back0
end LTF.H6.Descent
