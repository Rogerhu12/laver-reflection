import LTF.F.LinkedCover
import LTF.H6.BlockRead

/-! The residual carries its opened-list length. The actual failure
family supplies a trial when eliminating the names quantifier. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint.Decode
open LTF.H6 (block)
open LTF.H6.Binders (TrialAt Realizes)
open LTF.F.Live (frame decision)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (slot N someF both each arr eqn no eitherF)
open LTF.Endpoint.Signs (binds value assignment get)

variable {M : Type} [Ops M] [IsPA M]

theorem trialForNames (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m : M) : ∃ r, TrialAt (ext m (ext t ρ)) r := by
  let i := add (add (ρ 0) (num 323)) (add (ρ 2) (ρ 1))
  obtain ⟨r,h⟩ := LTF.F.Live.failureAt ρ ctx i
  refine ⟨r,?_⟩
  have tr : sat (ext r (ext i ρ)) I.datum.trial := ((sat_and ..).mp h).1
  unfold TrialAt
  have eq : ext r (ext i (ext (ρ 0) (ext (ρ 1) (ext (ρ 2) Fin.elim0)))) =
      ext r (ext i ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat (ext r (ext i (ext (ρ 0) (ext (ρ 1) (ext (ρ 2) Fin.elim0))))) I.datum.trial
  rw [eq]
  exact tr

private theorem finalEvidenceAt (σ : Fin 11 → M) :
    sat σ (H6.Binders.evidence (slot 5) (slot 8) (slot 9)
      (H6.worldAt (N 0)) 11) ↔ Realizes (σ 5) (σ 2) (σ 1) := by
  simp only [H6.Binders.evidence,binds,assignment,H6.worldAt,H6.Diagonal.world,value,LTF.Endpoint.Signs.get,
    each,arr,eitherF,no,eqn,both,someF,sat_ex,sat_and,sat,sat_read,sat_suffix,
    H6.Read.positive,H6.Free.sat_positive,H6.Names.Code.sat_dom]
  <;> rfl

theorem selectedLength (ρ : Fin 5 → M) (e : M)
    (trial : ∃ u, TrialAt ρ u) (h : sat (ext e ρ) block.selected) :
    Drops e (ρ 1) (num 0) := by
  change sat (ext e ρ) (H6.Read.residual (slot 5) (N 0) (slot 3) true 6) at h
  simp only [H6.Read.residual,someF,both,eqn,sat_ex,sat_and] at h
  obtain ⟨b,c,d,p,_,_,len,_,allNames⟩ := h
  have names := (H6.Binders.namesAt ρ
    (ext p (ext d (ext c (ext b (ext e ρ)))))
    (H6.Binders.evidence (slot 5) (slot 8) (slot 9)) (by
      intro u
      repeat' first | apply coordinate | rfl | exact emptyEq)).mp allNames
  obtain ⟨u,hu⟩ := trial
  obtain ⟨v,bind,_,_⟩ := (finalEvidenceAt
    (ext u (ext p (ext d (ext c (ext b (ext e ρ))))))).mp (names u hu)
  have eq : ρ 1 = add (num 0) d := len
  rw [zero_add] at eq
  rw [eq]
  exact bind.1

theorem signLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t e : M)
    (h : sat (ext e (ext m (ext t ρ))) block.selected) :
    Drops e t (num 0) :=
  selectedLength _ _ (trialForNames ρ ctx t m) h

theorem bodyLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t k e : M)
    (h : sat (ext e (ext k (ext m (ext t ρ)))) block.continuation) :
    ∃ d, t = add k d ∧ Drops e d (num 0) := by
  have state := (H6.Binders.stateAt (ext m (ext t ρ)) e k).mp h
  obtain ⟨b,c,d,p,_,_,len,_,real⟩ := state
  obtain ⟨u,hu⟩ := trialForNames ρ ctx t m
  obtain ⟨v,bind,_,_⟩ := real u hu
  exact ⟨d,len,bind.1⟩

theorem nonzeroSelectedNegative (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (m t : M) (ne : t ≠ num 0) :
    ¬ sat (ext (num 0) (ext m (ext t ρ))) block.selected := by
  intro h
  exact ne (LTF.F.Live.nilLength (signLength ρ ctx m t (num 0) h))

theorem chosenChild (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (i r z u t m k v : M)
    (h : sat (ext v (ext (num 0) (ext k (frame ρ i r z u t m))))
      (decision block)) :
    t = S k ∧ ∃ x, v = pair x (num 0) ∧
      sat (ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))) block.number ∧
      sat (ext v (ext k (ext m (ext t ρ)))) block.continuation := by
  let σ := frame ρ i r z u t m
  let η := ext v (ext (num 0) (ext k σ))
  have both := (sat_and ..).mp ((sat_and ..).mp h).1
  obtain ⟨x,hx⟩ := (sat_ex ..).mp both.1
  have digit := (sat_and ..).mp hx
  have eq : v = pair x (num 0) := digit.1
  have child := both.2
  rw [Chase.childAt,sat_sub,Block.body,sat_sub] at child
  have a : (fun j => val (fun s => val η ((Sub.shift 10).up s))
      (Block.fields.up.up j)) = ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [a] at child
  obtain ⟨d,ht,hd⟩ := bodyLength ρ ctx m t k v child
  rw [eq] at hd
  rw [LTF.F.Live.singletonLength hd,add_succ,add_zero] at ht
  refine ⟨ht,x,eq,?_,child⟩
  have dom := digit.2
  rw [Block.domain,sat_sub] at dom
  have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
      ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [b] at dom
  exact dom

#print axioms selectedLength
#print axioms bodyLength
#print axioms chosenChild
end LTF.SUPPLY.Blank
