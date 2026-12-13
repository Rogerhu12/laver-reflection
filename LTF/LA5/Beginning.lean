import LTF.LA5.Signs
import LTF.LA5.Peel
import LTF.LA5.Special
import LTF.A.SubInterpret

/-! A05. The initial residual uses depth zero, the original number
of binders and the empty name list. No new translation is chosen. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open LaverReflection (slot N plus inc someF each both arr eqn)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {M : Type} [Ops M] [IsPA M]

private theorem nilBinds (ρ : Fin 13 → M) (he : ρ 6 = num 0) (hd : ρ 3 = num 0) :
    sat ρ (Signs.binds (slot 6) (slot 9) (slot 12) 13) := by
  rw [Signs.binds,both,sat_and,sat_suffix]
  constructor
  · change Drops (ρ 6) (ρ 3) (num 0)
    rw [he,hd]
    exact drops_start _
  · intro j l h
    change ρ 3 = add j (S l) at h
    rw [hd,add_succ] at h
    have pos := zero_lt_succ (add j l)
    rw [← h] at pos
    exact (lt_irrefl _ pos).elim

private theorem start (ρ : Fin 6 → M) (m t : M)
    (header : ρ 5 = pair t m) (h : sat ρ (I.Lines.interpreted Signs.truth)) :
    sat (ext (num 0) (ext t (ext m (ext t (fun i : Fin 3 => ρ i.succ.succ.succ)))))
      block.continuation := by
  rw [I.Lines.interpreted,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨p,hp⟩ := (sat_ex ..).mp hu
  rw [sat_and,sat_and,I.sat_skip,I.Lines.binary,sat_instanceGraph] at hp
  obtain ⟨⟨l,len,formed,d,x,c,src,dst,cert⟩,tr,truth⟩ := hp
  change ρ 5 = pair d x at src
  change u = pair d c at dst
  have dt := (pair_inj (src.symm.trans header)).1
  subst d
  have pos : Positive p (num 0) := fromTruth (ext p ρ) truth (num 0)
  have trans := ordinary u p (num 0) tr pos
  rw [dst] at trans
  have proof := peel t c p trans
  change sat _ (Signs.residual (slot 6) (slot 5) (slot 3) false 7)
  simp only [Signs.residual,someF,both,eqn,sat_ex,sat_and,Bool.false_eq_true,↓reduceIte,
    sat_instanceGraph,satProv]
  refine ⟨u,c,num 0,p,⟨l,len,formed,t,x,c,src,dst,cert⟩,dst,?_,proof,?_⟩
  · exact (add_zero t).symm
  · intro trial _
    let ξ := ext (num 0) (ext t (ext m (ext t (fun i : Fin 3 => ρ i.succ.succ.succ))))
    let η := ext (num 0) (ext trial (ext p (ext (num 0) (ext c (ext u ξ)))))
    refine (sat_ex ..).mpr ⟨num 0,(sat_and ..).mpr ⟨?_,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩
    · exact nilBinds η rfl rfl
    · exact assigned η (slot 11) (inc (plus (slot 0) (slot 1))) (slot 12)
    · exact (atResidual η (slot 11) (inc (plus (slot 0) (slot 1)))).mpr pos

/-- Drop only the four slots hidden by Block.fields. The chosen
instance, original parameter list, proof code and header are preserved. -/
private theorem beginAt (ρ : Fin 9 → M)
    (head : sat ρ Block.header)
    (h : sat ρ (I.Lines.interpreted Signs.truth).lift.lift.lift) :
    sat ρ (Block.beginBlock block) := by
  let σ := fun i : Fin 6 => ρ i.succ.succ.succ
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub] at h
  have init := start σ (ρ 0) (ρ 1) head h
  rw [Block.beginBlock,Block.top,sat_inst,Block.atCount,sat_sub,Block.body,sat_sub]
  let τ := ext (ρ 1) ρ
  let η := ext (num 0) τ
  have env : (fun j => val η (Block.fields.up.up j)) =
      ext (num 0) (ext (ρ 1) (ext (ρ 0) (ext (ρ 1) (fun i : Fin 3 => σ i.succ.succ.succ)))) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
    | ⟨i+7,hj⟩ => omega
  have plug : (fun j => val (ext (num 0) ρ) ((Laver.Arith.Sub.plug (.var 1 : Term 9)).up j)) = η := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  change sat (fun j => val (fun l => val (ext (num 0) ρ)
    ((Laver.Arith.Sub.plug (.var 1 : Term 9)).up l)) (Block.fields.up.up j)) block.continuation
  rw [plug,env]
  exact init

/-- The two semantic hypotheses suffice even without inspecting the
last, accepted-input entry of the fixed context. -/
theorem beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block) := by
  apply I.consequence
  intro N ops pa ρ ctx
  exact beginAt ρ (ctx _ (.head _)) (ctx _ (.tail _ (.head _)))

end LTF.LA5
