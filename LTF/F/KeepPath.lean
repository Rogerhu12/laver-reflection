import LTF.F.LinkedCover

/-! The next name depends only on the original fields and the list
already opened. Independence includes the minimality test. -/
namespace LTF.F.Live.Names
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

def Success (ρ : Fin 3 → M) (t m k e v : M) :=
  (∃ x, v = pair x e ∧ sat (ext x (ext v (ext e (ext k (ext m (ext t ρ))))))
    LTF.Endpoint.block.number) ∧
    sat (ext v (ext k (ext m (ext t ρ)))) LTF.Endpoint.block.continuation

def Forced (ρ : Fin 3 → M) (t m k e v : M) :=
  Success ρ t m k e v ∧ ∀ y, lt y v → ¬ Success ρ t m k e y

def Retains (ρ : Fin 3 → M) (t m w : M) :=
  ∀ k e, Gets w (S k) e → ∀ v, Forced ρ t m k e v → Gets w k v

private def goalF : Form 12 :=
  .and (Chase.child (Block.domain LTF.Endpoint.block))
    (Chase.childAt (Block.body LTF.Endpoint.block))

omit [IsPA M] in
private theorem goalAt (ρ : Fin 3 → M) (i r z u t m k e v : M) :
    sat (ext v (ext e (ext k (frame ρ i r z u t m)))) goalF ↔
    Success ρ t m k e v := by
  let η := ext v (ext e (ext k (frame ρ i r z u t m)))
  rw [goalF,sat_and,Success,Chase.child,sat_ex,Chase.childAt,sat_sub,Block.body,sat_sub]
  have a : (fun j => val (fun s => val η ((Sub.shift 10).up s)) (Block.fields.up.up j)) =
      ext v (ext k (ext m (ext t ρ))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [a]
  apply and_congr _ Iff.rfl
  apply exists_congr
  intro x
  rw [sat_and,Block.domain,sat_sub]
  have b : (fun j => val (ext x η) (Block.fields.up.up.up.up j)) =
      ext x (ext v (ext e (ext k (ext m (ext t ρ))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [b]
  rfl

omit [IsPA M] in
theorem forceAt (ρ : Fin 3 → M) (i r z u t m k e v : M) :
    sat (ext v (ext e (ext k (frame ρ i r z u t m)))) (decision LTF.Endpoint.block) ↔
    Forced ρ t m k e v := by
  change sat _ (Code.first goalF) ↔ _
  rw [Code.first,sat_and,Forced,goalAt,Code.below,sat]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro y
  rw [sat,I.sat_skip,sat,sat,goalAt]
  rfl

theorem forcedOfSuccess (ρ : Fin 3 → M) (t m k e v : M)
    (h : Success ρ t m k e v) : ∃ y, Forced ρ t m k e y := by
  let z : M := num 0
  let σ := frame ρ z z z z t m
  have rule := sound (Code.minimum Joint.order goalF) (ext e (ext k σ))
  rw [sat,sat_ex,sat_ex] at rule
  obtain ⟨y,hy⟩ := rule ⟨v,(goalAt ρ z z z z t m k e v).mpr h⟩
  exact ⟨y,(forceAt ρ z z z z t m k e y).mp hy⟩

theorem keepAt (ρ : Fin 3 → M) (i r z u t m w : M) (field : Gets u (num 3) w) :
    sat (frame ρ i r z u t m) (Chase.keep (Block.body LTF.Endpoint.block)
      LTF.Endpoint.block.path (Block.domain LTF.Endpoint.block)) ↔ Retains ρ t m w := by
  let σ := frame ρ i r z u t m
  rw [Chase.keep,sat,Retains]
  apply forall_congr'
  intro k
  rw [sat]
  apply forall_congr'
  intro e
  rw [sat,parentPath σ w k e field,sat]
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro v
  rw [sat]
  apply imp_congr (forceAt ρ i r z u t m k e v)
  rw [Chase.childAt,sat_sub]
  have f : (fun j => val (ext v (ext e (ext k σ))) ((Sub.shift 10).up j)) =
      ext v (ext k σ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [f,pathAt σ w k v field]


#print axioms keepAt
end LTF.F.Live.Names
