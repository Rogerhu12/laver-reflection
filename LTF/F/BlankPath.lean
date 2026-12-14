import LTF.F.Terminal

/-! The path consisting of empty lists works when no first child
can be retained at an empty list and the terminal sign is negative.
At zero binders there is no child condition at all. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open LTF.G.UnitPA.Coded (sat_read)

variable {M : Type} [Ops M] [IsPA M]

theorem blankPath (n : M) :
    ∃ w, ∀ k e, Gets w k e ↔ lt k n ∧ e = num 0 := by
  let P := fun l : M => ∃ w, ∀ k e, Gets w k e ↔ lt k l ∧ e = num 0
  have d : Definable P := by
    unfold P Definable Gets
    repeat' first
      | apply H.dp_drops
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply dp_lt
      | apply dp_eq
      | apply dp_and
      | apply dp_iff
      | apply dp_all
      | apply dp_ex
  apply induction_on n d
  · refine ⟨num 0,fun k e => ⟨?_,?_⟩⟩
    · rintro ⟨y,hy,_⟩
      exact (not_lt_zero y hy).elim
    · exact fun h => (not_lt_zero k h.1).elim
  · rintro n ⟨w,hw⟩
    refine ⟨pair (num 0) w,fun k e => ?_⟩
    rcases zero_or_succ k with rfl | ⟨j,rfl⟩
    · exact ⟨fun h => ⟨zero_lt_succ _,gets_unique h (gets_first _ _)⟩,
        fun h => by rw [h.2]; exact gets_first _ _⟩
    · constructor
      · rintro ⟨y,_,h⟩
        have q := drops_cons_iff.mp h
        have bound := lt_of_lt_of_le (snd_lt_pair e y) (lt_succ.mp q.2.1)
        obtain ⟨hj,he⟩ := (hw j e).mp ⟨y,bound,q⟩
        exact ⟨succ_lt_succ hj,he⟩
      · intro h
        exact gets_next _ ((hw j e).mpr
          ⟨lt_of_lt_of_le (lt_succ_self j) (lt_succ.mp h.1),h.2⟩)

def aux (B p q w : M) : M := pair B (pair p (pair q (pair w (num 0))))

theorem fieldThree (B p q w : M) : Gets (aux B p q w) (num 3) w := by
  have h (n : Nat) : (num (n+1) : M) = S (num n) := num_add n 1
  rw [h 2,h 1,h 0]
  exact gets_next B (gets_next p (gets_next q (gets_first w _)))

theorem pathAt (σ : Fin 9 → M) (w k e : M) (field : Gets (σ 2) (num 3) w) :
    sat (ext e (ext k σ)) LTF.Endpoint.block.path ↔ Gets w k e := by
  change sat (ext e (ext k σ)) (.ex (.and (I.Trial.read (.var 5) (.num 3) (.var 0))
    (I.Trial.read (.var 0) (.var 2) (.var 1)))) ↔ _
  rw [sat_ex]
  constructor
  · rintro ⟨v,h⟩
    rw [sat_and,sat_read,sat_read] at h
    have eq : v = w := gets_unique h.1 field
    subst v
    exact h.2
  · intro h
    refine ⟨w,?_⟩
    rw [sat_and,sat_read,sat_read]
    exact ⟨field,h⟩

theorem parentPath (σ : Fin 9 → M) (w k e : M) (field : Gets (σ 2) (num 3) w) :
    sat (ext e (ext k σ)) (Chase.parentAt LTF.Endpoint.block.path) ↔ Gets w (S k) e := by
  rw [Chase.parentAt,sat_sub]
  have f : (fun j => val (ext e (ext k σ)) ((succSub 9).up j)) =
      ext e (ext (S k) σ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f,pathAt σ w _ _ field]

theorem extraOfBlank (ρ : Fin 3 → M) (i r u z j w : M)
    (field : Gets u (num 3) w) (head : Gets w (num 0) (num 0)) :
    sat (env ρ i r u z j) LTF.Endpoint.extra := by
  simp only [LTF.Endpoint.extra,LaverReflection.each,LaverReflection.arr,
    LTF.Endpoint.Signs.get,sat,sat_read]
  intro t m _ _ path hp e he x hx
  have ep : path = w := gets_unique hp field
  subst path
  have ee : e = num 0 := gets_unique he head
  have g : Gets e j x := hx
  rw [ee] at g
  obtain ⟨y,hy,_⟩ := g
  exact (not_lt_zero y hy).elim

def decision (D : Block.Data) : Form 12 :=
  Code.first (.and (Chase.child (Block.domain D)) (Chase.childAt (Block.body D)))

def noChild (D : Block.Data) (σ : Fin 9 → M) : Prop :=
  ∀ k, lt k (σ 1) → ∀ v, ¬ sat (ext v (ext (num 0) (ext k σ))) (decision D)

theorem blankCompatible (σ : Fin 9 → M) (w : M)
    (field : Gets (σ 2) (num 3) w)
    (entries : ∀ k e, Gets w k e ↔ lt k (S (σ 1)) ∧ e = num 0)
    (stop : noChild LTF.Endpoint.block σ)
    (negative : ¬ sat (ext (num 0) σ) (Block.sign LTF.Endpoint.block))
    (no : ¬ sat σ (Block.stamp graphs)) :
    sat σ (Block.compatible LTF.Endpoint.block graphs) := by
  rw [Block.compatible,sat_and,sat_and]
  refine ⟨?_,?_,?_⟩
  · rw [Block.top,sat_inst,atCount,pathAt σ w _ _ field]
    exact (entries _ _).mpr ⟨lt_succ_self _,rfl⟩
  · rw [Chase.keep,sat]
    intro k
    rw [sat]
    intro e
    rw [sat,parentPath σ w k e field]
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
    rw [sat,Block.last,atCount,pathAt σ w _ _ field,sat_iff,sat_lift]
    intro h
    have eq := ((entries _ _).mp h).2
    subst e
    exact ⟨fun yes => (negative yes).elim,fun yes => (no yes).elim⟩

theorem blockTestAt (D : Block.Data) (ρ : Fin 3 → M) (i r u z j t m : M)
    (hb : ρ 2 = pair t m)
    (ok : sat (frame ρ i r z u t m) (Block.compatible D graphs)) :
    sat (env ρ i r u z j) (Block.test D graphs) := by
  rw [Block.test,sat]
  intro _
  rw [sat]
  intro t'
  rw [sat]
  intro m'
  rw [sat]
  intro tag
  have b : ρ 2 = pair t' m' := tag
  obtain ⟨e,f⟩ := pair_inj (b.symm.trans hb)
  subst t'
  subst m'
  rw [sat_sub]
  have g : (fun x => val (ext m (ext t (env ρ i r u z j))) (Block.slots x)) =
      frame ρ i r z u t m := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [g]
  exact ok

#print axioms blankCompatible
#print axioms extraOfBlank
end LTF.F.Live
