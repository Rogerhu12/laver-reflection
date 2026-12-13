import LTF.F.BlankCover

/-! The length hidden in an H5 residual is recoverable even without
any soundness theorem for the translation or positive diagrams. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

private theorem trialForNames (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) :
    ∃ r, sat (ext r (ext (S (add (ρ 2) (ρ 1))) ρ)) I.datum.trial := by
  obtain ⟨r,h⟩ := failureAt ρ ctx (S (add (ρ 2) (ρ 1)))
  exact ⟨r,((sat_and ..).mp h).1⟩

theorem signLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t e : M)
    (h : sat (ext e (ext m (ext t ρ))) LTF.Endpoint.block.selected) :
    Drops e t (num 0) := by
  obtain ⟨b,hb⟩ := (sat_ex ..).mp h
  obtain ⟨c,hc⟩ := (sat_ex ..).mp hb
  obtain ⟨d,hd⟩ := (sat_ex ..).mp hc
  obtain ⟨p,hp⟩ := (sat_ex ..).mp hd
  have z := (sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp hp).2).2
  have len : t = add (num 0) d := z.1
  rw [zero_add] at len
  have allNames := ((sat_and ..).mp z.2).2
  obtain ⟨r,hr⟩ := trialForNames ρ ctx
  have atR := allNames r
  have useR := atR (by
    rw [sat_sub]
    refine (show ∀ σ : Fin 5 → M, σ = ext r (ext (S (add (ρ 2) (ρ 1))) ρ) →
        sat σ I.datum.trial from fun _ eq => eq.symm ▸ hr) _ ?_
    repeat' first | apply coordinate | rfl | exact emptyEq)
  obtain ⟨v,hv⟩ := (sat_ex ..).mp useR
  have suffix := ((sat_and ..).mp ((sat_and ..).mp hv).1).1
  rw [len]
  exact (sat_suffix ..).mp suffix

theorem bodyLength (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad) (m t k e : M)
    (h : sat (ext e (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation) :
    ∃ d, t = add k d ∧ Drops e d (num 0) := by
  obtain ⟨b,hb⟩ := (sat_ex ..).mp h
  obtain ⟨c,hc⟩ := (sat_ex ..).mp hb
  obtain ⟨d,hd⟩ := (sat_ex ..).mp hc
  obtain ⟨p,hp⟩ := (sat_ex ..).mp hd
  have z := (sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp hp).2).2
  refine ⟨d,z.1,?_⟩
  have allNames := ((sat_and ..).mp z.2).2
  obtain ⟨r,hr⟩ := trialForNames ρ ctx
  have atR := allNames r
  have useR := atR (by
    rw [sat_sub]
    refine (show ∀ σ : Fin 5 → M, σ = ext r (ext (S (add (ρ 2) (ρ 1))) ρ) →
        sat σ I.datum.trial from fun _ eq => eq.symm ▸ hr) _ ?_
    repeat' first | apply coordinate | rfl | exact emptyEq)
  obtain ⟨v,hv⟩ := (sat_ex ..).mp useR
  have suffix := ((sat_and ..).mp ((sat_and ..).mp hv).1).1
  exact (sat_suffix ..).mp suffix

theorem nilLength {d : M} (h : Drops (num 0) d (num 0)) : d = num 0 := by
  have a := drops_budget h
  rw [add_zero] at a
  exact le_antisymm a (zero_le _)

theorem singletonLength {x d : M} (h : Drops (pair x (num 0)) d (num 0)) :
    d = S (num 0) := by
  rcases zero_or_succ d with rfl | ⟨k,rfl⟩
  · have h0 := drops_zero.mp h
    have pos := pair_pos x (num 0)
    rw [← h0] at pos
    exact (not_lt_zero _ pos).elim
  · exact congrArg S (nilLength (drops_cons_iff.mp h))

theorem chosenChild (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (i r z u t m k v : M)
    (h : sat (ext v (ext (num 0) (ext k (frame ρ i r z u t m))))
      (decision LTF.Endpoint.block)) :
    t = S k ∧ ∃ x, v = pair x (num 0) ∧
      sat (ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ)))))) LTF.Endpoint.block.number ∧
      sat (ext v (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation := by
  let σ := frame ρ i r z u t m
  let η := ext v (ext (num 0) (ext k σ))
  have both := (sat_and ..).mp ((sat_and ..).mp h).1
  obtain ⟨x,hx⟩ := (sat_ex ..).mp both.1
  have digit := (sat_and ..).mp hx
  have eq : v = pair x (num 0) := digit.1
  have child := both.2
  rw [Chase.childAt,sat_sub,Block.body,sat_sub] at child
  have a : (fun j => val (fun s => val η ((Sub.shift 10).up s)) (Block.fields.up.up j)) =
      ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [a] at child
  obtain ⟨d,ht,hd⟩ := bodyLength ρ ctx m t k v child
  rw [eq] at hd
  rw [singletonLength hd,add_succ,add_zero] at ht
  refine ⟨ht,x,eq,?_,child⟩
  have dom := digit.2
  rw [Block.domain,sat_sub] at dom
  have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
      ext x (ext v (ext (num 0) (ext k (ext m (ext t ρ))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [b] at dom
  exact dom

#check chosenChild
#print axioms chosenChild
#print axioms signLength
end LTF.F.Live
