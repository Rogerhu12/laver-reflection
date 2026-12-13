import LTF.I.SignPositive
import LTF.I.ReadSplit
import LTF.Endpoint.Remaining

/-! The zero-prefix rule at Endpoint.block. Opening four existentials
keeps the closed instance, matrix, binding depth and set output. -/
namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof Context)
open A.Model
open LTF.F.Internal
open LTF.F.Joint.Decode (coordinate emptyEq semanticCtx)
open B.Internal (pairT nodeT)
open Translate.PAInd (satDerived blockMatrix)
open Endpoint Transport
open LaverReflection (slot)

def remain (s : Form 11) : Form 7 :=
  let g : Form 11 := B.Internal.Horn.prov Translate.program
    (nodeT 5 [.var 5,.var 2,.var 1,.var 0])
  let p : Form 11 := .and (A.Outer.instanceGraph (.var 10) (.var 9) (.var 3))
    (.and (.eq (.var 3) (pairT (.var 7) (.var 2)))
      (.and (.eq (.var 7) (.add (.var 5) (.var 1))) (.and g s)))
  .ex (.ex (.ex (.ex p)))

def selected (s : Form 10) : Form 6 :=
  let g : Form 10 := B.Internal.Horn.prov Translate.program (nodeT 4 [.var 2,.var 1,.var 0])
  let p : Form 10 := .and (A.Outer.instanceGraph (.var 9) (.var 8) (.var 3))
    (.and (.eq (.var 3) (pairT (.var 6) (.var 2)))
      (.and (.eq (.var 6) (.add (.num 0) (.var 1))) (.and g s)))
  .ex (.ex (.ex (.ex p)))

def finalSign := lastSign (slot 5) (slot 8) (slot 9) 10
def pendingSign := lastSign (slot 6) (slot 9) (slot 10) 11

theorem finalEq : Endpoint.block.selected = selected finalSign := rfl
theorem pendingEq : Endpoint.block.continuation = remain pendingSign := rfl

theorem moveSign : finalSign.sub (ins 10) = pendingSign :=
  lastAt (n := 10) (by decide) (high 5 (by decide) (by decide))
    (high 8 (by decide) (by decide)) (high 9 (by decide) (by decide))

private theorem atZero {M : Type} [Ops M] [IsPA M] (η : Fin 5 → M) (e : M) (s : Form 10)
    (u : Fin 7 → M) (v : Fin 6 → M) (hu : u = ext e (ext (num 0) η)) (hv : v = ext e η) :
    sat u (remain (s.sub (ins 10))) → sat v (selected s) := by
  subst u
  subst v
  simp only [remain,selected,sat_ex,sat_and]
  rintro ⟨x,c,d,p,inst,hx,ht,g,ok⟩
  refine ⟨x,c,d,p,?_,?_,?_,?_,?_⟩
  · rw [sat_instanceGraph] at inst ⊢
    exact inst
  · rw [sat] at hx ⊢
    exact hx
  · rw [sat] at ht ⊢
    exact ht
  · rw [satDerived] at g ⊢
    exact blockMatrix (c := c) (d := d) (p := p) g
  · rw [sat_sub] at ok
    have swap {f g : Fin 10 → M} (h : sat f s) (he : f = g) : sat g s := he ▸ h
    refine swap ok ?_
    repeat' first | apply coordinate | rfl | exact emptyEq

theorem matrix {Γ : Context 9} : Proof Γ (Block.matrix Endpoint.block) := by
  apply I.consequence
  intro M _ _ ρ _
  rw [Block.matrix,sat]
  intro e
  rw [sat,Block.last,Block.atCount,Block.body,Block.sign,pendingEq,finalEq,← moveSign,
    sat_sub,sat_sub,sat_sub]
  refine atZero (fun i => val ρ (Block.fields i)) e finalSign _ _ ?_ ?_
  all_goals repeat' first | apply coordinate | rfl | exact emptyEq

theorem endAt : Proof (semanticCtx Signs.truth) (Block.matrix Endpoint.block) := matrix

theorem read (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock Endpoint.block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) :
    Endpoint.r.Read :=
  F.Joint.Decode.readBlock candidate extra Endpoint.block Signs.truth Signs.level beginning one endAt

example (h : Endpoint.Remaining) : Endpoint.r.Read := read h.beginning h.one

#check endAt
#print axioms endAt
#check read
#print axioms read

end LTF.I.EndUse
