import LTF.I.ReadSplit
import LTF.LA7.Matrix
import LTF.I.ReadingDef

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (coordinate emptyEq semanticCtx)
open B.Internal (pairT nodeT)
open Translate.PAInd (satDerived)
open Endpoint
open LaverReflection (slot)

def remain (s : Form 11) : Form 7 :=
  let g : Form 11 := B.Internal.Horn.prov Translate.program
    (nodeT 5 [.var 5,.var 2,.var 1,.var 0])
  let p : Form 11 := .and (A.Outer.instanceGraph (.var 10) (.var 9) (.var 3))
    (.and (.eq (.var 3) (pairT (.var 7) (.var 2)))
      (.and (.eq (.var 7) (.add (.var 5) (.var 1))) (.and g s)))
  .ex (.ex (.ex (.ex p)))

def pendingSign := LA7.Transport.nameTail (slot 6) (slot 9) (slot 10) 11

theorem pendingEq : Endpoint.block.continuation = remain pendingSign := rfl

theorem read (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock Endpoint.block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) :
    Endpoint.r.Read :=
  F.Joint.Decode.readBlock candidate extra Endpoint.block Signs.truth Signs.level beginning one LA7.endAt

/-- The new slots are p,d,c,b,e,k,m,t,d₀,a,b₀. The ambient slots
are q,c,m,t,u,z,r,i,d₀,a,b₀. Neither u nor the trial is used here. -/
def initial : Laver.Arith.Sub 11 11 := fun i =>
  match i.val with
  | 0 => .var 0
  | 1 => .num 0
  | 2 => .var 1
  | 3 => input
  | 4 => .num 0
  | 5 => .var 3
  | 6 => .var 2
  | 7 => .var 3
  | 8 => .var 8
  | 9 => .var 9
  | _ => .var 10

private theorem startAt {M : Type} [Ops M] [IsPA M] (ρ : Fin 11 → M)
    (s : Form 7) (tail : Form 11) (ctx : SatCtx ρ (ordinaryCtx s))
    (ok : sat ρ (tail.sub initial)) (u : Fin 7 → M)
    (hu : u = ext (num 0) (ext (ρ 3) (ext (ρ 2) (ext (ρ 3)
      (ext (ρ 8) (ext (ρ 9) (ext (ρ 10) Fin.elim0))))))) : sat u (remain tail) := by
  subst u
  have inst : sat ρ (A.Outer.instanceGraph (.var 10) (.var 9) input) :=
    ctx _ (.tail _ (.tail _ (.tail _ (.head _))))
  have g : sat ρ (B.Internal.Horn.prov Translate.program
      (nodeT 5 [.var 3,.var 1,.num 0,.var 0])) := ctx _ (.head _)
  simp only [remain,sat_ex,sat_and]
  refine ⟨val ρ input,ρ 1,num 0,ρ 0,?_,?_,?_,?_,?_⟩
  · rw [sat_instanceGraph] at inst ⊢
    exact inst
  · rw [sat]
    rfl
  · rw [sat]
    exact (add_zero (ρ 3)).symm
  · rw [satDerived] at g ⊢
    exact g
  · rw [sat_sub] at ok
    have swap {f g : Fin 11 → M} (h : sat f tail) (he : f = g) : sat g tail := he ▸ h
    refine swap ok ?_
    repeat' first | apply coordinate | rfl | exact emptyEq

def Uniform : Form 11 := pendingSign.sub initial

theorem beginOrdinary (uniform : Proof (ordinaryCtx Signs.truth) Uniform) :
    Proof (ordinaryCtx Signs.truth) (Block.beginBlock Endpoint.block).lift.lift := by
  apply I.consequence
  intro M _ _ ρ ctx
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Block.beginBlock,Block.top,Block.atCount,
    Block.body,pendingEq,sat_inst,sat_sub,sat_sub]
  refine startAt ρ Signs.truth pendingSign ctx (soundCtx uniform ρ ctx) _ ?_
  repeat' first | apply coordinate | rfl | exact emptyEq

def PeriodStart := Proof (specialCtx Signs.truth)
  (Block.beginBlock Endpoint.block).lift.lift.lift

theorem reading (uniform : Proof (ordinaryCtx Signs.truth) Uniform) (fixed : PeriodStart)
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) : Endpoint.r.Read :=
  read (casesAt Signs.truth _ (beginOrdinary uniform) fixed) one

/-- The local interpretation is for the chosen trial. Recovering
uniformity over the trials quantified by Signs.onNames is separate. -/
theorem viaTruth
    (model : Translate.Internal.Realizes (ordinaryCtx Signs.truth) (lifted Signs.truth))
    (transfer : Proof (A.Outer.truth input (.num 0) :: ordinaryCtx Signs.truth) Uniform)
    (fixed : PeriodStart)
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) :
    Endpoint.r.Read :=
  reading ((Proof.intro transfer).mp (ordinaryTruth Signs.truth model.interprets)) fixed one

#check beginOrdinary
#print axioms beginOrdinary
#check reading
#print axioms reading
#check viaTruth
#print axioms viaTruth

end LTF.I.EndUse
