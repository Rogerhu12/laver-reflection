import LTF.SUPPLY.BlankLength

/-! Empty-list paths for any block with the common list path.
The body and both semantic signs remain parameters of the block. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.F.Live (frame env atCount noChild)
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

theorem compatible (D : Block.Data) (path : D.path = LTF.Endpoint.block.path)
    (σ : Fin 9 → M) (w : M)
    (field : Gets (σ 2) (num 3) w)
    (entries : ∀ k e, Gets w k e ↔ lt k (S (σ 1)) ∧ e = num 0)
    (stop : noChild D σ)
    (negative : ¬ sat (ext (num 0) σ) (Block.sign D))
    (no : ¬ sat σ (Block.stamp graphs)) :
    sat σ (Block.compatible D graphs) := by
  rw [Block.compatible,sat_and,sat_and]
  refine ⟨?_,?_,?_⟩
  · rw [Block.top,sat_inst,atCount,path,LTF.F.Live.pathAt σ w _ _ field]
    exact (entries _ _).mpr ⟨lt_succ_self _,rfl⟩
  · rw [Chase.keep,sat]
    intro k
    rw [sat]
    intro e
    rw [sat,path,LTF.F.Live.parentPath σ w k e field]
    intro h
    obtain ⟨bound,eq⟩ := (entries _ _).mp h
    subst e
    rw [sat]
    intro v
    rw [sat]
    intro hv
    exact (stop k (lt_of_lt_of_le (lt_succ_self k) (lt_succ.mp bound)) v hv).elim
  · rw [sat]
    intro e
    rw [sat,Block.last,atCount,path,LTF.F.Live.pathAt σ w _ _ field,sat_iff,sat_lift]
    intro h
    have eq := ((entries _ _).mp h).2
    subst e
    exact ⟨fun yes => (negative yes).elim,fun yes => (no yes).elim⟩

theorem extraOfBlank (ρ : Fin 3 → M) (i r u z j w : M)
    (field : Gets u (num 3) w) (head : Gets w (num 0) (num 0)) :
    sat (env ρ i r u z j) H6.extra := by
  simp only [H6.extra,LaverReflection.each,LaverReflection.arr,
    LTF.Endpoint.Signs.get,sat,sat_read]
  intro t m _ _ path hp e he x hx
  have ep : path = w := gets_unique hp field
  subst path
  have ee : e = num 0 := gets_unique he head
  have g : Gets e j x := hx
  rw [ee] at g
  obtain ⟨y,hy,_⟩ := g
  exact (not_lt_zero y hy).elim

theorem negativeOfEmptySign (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m : M) (tag : ρ 2 = pair t m)
    (neg : Proof I.Schedule.bad (LTF.F.Live.emptySign H6.block)) :
    ¬ sat (ext (num 0) (ext m (ext t ρ))) H6.block.selected := by
  intro yes
  have ht := LTF.F.Live.nilLength (signLength ρ ctx m t (num 0) yes)
  have q := soundCtx neg ρ ctx
  rw [LTF.F.Live.emptySign,sat] at q
  have a := q t
  rw [sat] at a
  have b := a m
  have out := b tag ht
  rw [sat,sat_inst] at out
  exact out yes

theorem stopOfNoOpening (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (t m : M) (tag : ρ 2 = pair t m)
    (stop : Proof I.Schedule.bad (LTF.F.Live.noOpening H6.block))
    (i r z u : M) : noChild H6.block (frame ρ i r z u t m) := by
  intro k _ v hv
  obtain ⟨ht,x,eq,n,body⟩ := chosenChild ρ ctx i r z u t m k v hv
  exact LTF.F.Live.openAt H6.block ρ t m k v x
    (soundCtx stop ρ ctx) tag ht eq n body

#print axioms compatible
#print axioms extraOfBlank
#print axioms negativeOfEmptySign
#print axioms stopOfNoOpening
end LTF.SUPPLY.Blank
