import LTF.CHOICE.Scope
import LTF.CHOICE.Logbook
import LTF.CHOICE.CollapseBuild
import LTF.CHOICE.LiftOrderCode

namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {S t i b g f : X} {A : Recipe}

def Matched (r : X → X → Prop) (S f i : X) :=
  ∀ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g → Previous r f i b g

theorem Coded.matched {i j k : Nat} :
    Coded (fun r a => Matched r (a i) (a j) (a k)) := by
  unfold Matched
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.fields
  unfold Previous
  apply Coded.ex
  exact Coded.both Coded.reads Coded.op

namespace Build
variable (U : Build r S t)

def index (m : r i t) : Sites r U.D.tail := ⟨i,by rw [U.tail]; exact m⟩

theorem alignedAt (m : r i t) (a : Matched r S U.f i) :
    OrderCode.AlignedAt U.A r U.levels U.f S i := by
  obtain ⟨γ,d,ν,k,l,p,b,g,u⟩ := U.total i m
  let y := U.index m
  have v := U.row y γ d ν k l p b g u
  have rep := U.F.reports y
  have h := rep.same (a γ d ν k l p b g u)
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨γ,d,ν,k,l,p,_,rep,v.params,v.names,?_⟩
  intro γ' d' ν' k' l' p' b' g'
  refine ⟨fun z => z.unique u (U.one i m),?_⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  exact u

theorem testAt (B : Base r) (rich : Rich r) (h : A.Log r S t) (i : X) (m : r i t) :
    Matched r S U.f i := by
  let V := fun j => r j t → Matched r S U.f j
  have d : TypedPure r id V := by
    unfold V
    apply TypedPure.imp (.mem .root (.param t))
    apply (Coded.matched (i := 1) (j := 2) (k := 0)).pure (fun z => three z S U.f)
    intro n
    match n with
    | 0 => exact .root
    | 1 => exact .param S
    | _+2 => exact .param U.f
  suffices V i from this m
  apply B.induct d
  intro j prev l γ d ν k w p b g e
  let a := U.index l
  have sub : ∀ z, r z j → r z t := U.F.ord.1 _ l
  have low : ∀ z, r z j ∨ z = j → r z t := by
    rintro z (zj|rfl)
    · exact sub _ zj
    exact l
  have rows : ∀ z, r z j → OrderCode.AlignedAt U.A r U.levels U.f S z :=
    fun z u => U.alignedAt (sub z u) (prev z u (sub z u))
  have q := A.order.test B rich (U.F.rest a) (U.F.ord.down l)
    (fun z u => (U.index (sub z u)).property) U.empty ⟨U.live.choose⟩ U.limits
    (fun z u => (U.direct z).trans (and_iff_right (.inl (low z u)))) rows
  have eq := A.order.unique B (h.line l e).2.2.1 q
  rw [eq.1,eq.2]
  exact (U.F.reports a).get B.toSets

theorem lastTest (B : Base r) (rich : Rich r) (h : A.Log r S t) :
    A.order.Test r S t U.L.base U.L.graph :=
  A.order.test B rich U.B U.F.ord (fun _ u => (U.index u).property) U.empty
    ⟨U.live.choose⟩ U.limits (fun i l => (U.direct i).trans (and_iff_right l))
    (fun i l => U.alignedAt l (U.testAt B rich h i l))

#print axioms lastTest
end Build
end LTF.CHOICE.Syntax
