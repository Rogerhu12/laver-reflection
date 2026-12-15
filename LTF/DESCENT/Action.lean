import LTF.DESCENT.History
import LTF.DESCENT.Motion
import LTF.TOP3.Connect

/-! Pass from the six objects in the TOP3 construction to an action
on the identical set quotient. The last name is identified by the
actual internal numeral program, including nonstandard indices. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.TOP3
open LTF.B.ArithGraph (InOmega)
variable {M X : Type} [Ops M] [IsPA M] {a : I.Levels} {ρ : Fin 8 → M}
  {w : World M X} {r : X → X → Prop} {R : TOP3.Reading a ρ r} {m : M}
  {l t V W e : X}

theorem motionOfAction (k : w.NumberOps) (rel : w.mem = r)
    (link : ∀ {d x}, R.link d x → w.read d = x)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ z, r z l ∧ ∀ i, r i z ↔ InOmega r i) (order : r l t)
    (src : Rank.Stage r l V) (dst : Rank.Stage r t W)
    (maps : FiniteGraph.Maps r e V W)
    (widths : Matrix.Widths r e V W) {h : M} {K : X}
    (hist : R.History h m K) (act : R.Action K l e) : Nonempty (k.Motion m) := by
  subst r
  have aligned : Aligned w R := link
  have last := aligned.last k hist
  subst K
  obtain ⟨_,u,band,det,first,start,step⟩ := act
  exact ⟨⟨l,t,V,W,e,u,band,⟨left,right⟩,above,order,⟨src,dst⟩,maps,widths,
    first,aligned.bandDef det,start _ k.first,step⟩⟩

theorem motionOfSteps (k : w.NumberOps) (rel : w.mem = r)
    (link : ∀ {d x}, R.link d x → w.read d = x)
    (left : G.Limit r l) (right : G.Limit r t)
    (above : ∃ z, r z l ∧ ∀ i, r i z ↔ InOmega r i) (order : r l t)
    (src : Rank.Stage r l V) (dst : Rank.Stage r t W)
    (maps : FiniteGraph.Maps r e V W)
    (move : Staged.Data r V W e) (put : Critical.Adjoin r)
    (steps : Unit.Steps R m e) : Nonempty (k.Motion m) := by
  obtain ⟨T⟩ := steps.traceOf (V := V) (W := W) move.support move.extensional put move.minimal
  have z : ∃ z, ∀ x, ¬ r x z := by
    rw [← rel]
    exact k.zero
  obtain ⟨h,K,hist⟩ := R.adjoinHistory m z put
  let θ := Reading.snoc 5 (Reading.snoc 4 (Reading.snoc 3
    (Reading.snoc 2 (Reading.snoc 1 (fun _ => K) l) t) V) W) e
  have family : Staged.Histories r θ := ⟨⟨left,right,src,dst⟩,order,maps⟩
  have widths := family.widths move
  have act : R.Action K l e :=
    TOP3.Reading.Trace.action T (θ := θ) hist family.toHistories maps widths
  exact motionOfAction k rel link left right above order src dst maps widths hist act

end LTF.DESCENT
