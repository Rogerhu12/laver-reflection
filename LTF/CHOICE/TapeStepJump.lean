import LTF.CHOICE.TapeStepGraph
import LTF.CHOICE.TapeStepImages
import LTF.CHOICE.LiftForce

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

namespace Step
variable (T : Step B F δ k m) {G R : LTF.CHOICE.Poset s} {V : Y}
include T

theorem jumpProduct (md : r d δ) (reg : Regular r d) (dc : BelowDC r d)
    (keys : Product r d δ U) (v : ColumnValues B d δ L) (lower : Presents r d U L P)
    (h : Carries r s k P Q) (b : m P.base = G.base) (z : m P.graph = G.graph)
    (left : Presents s (k d) (k U) (m L) Q) (big : Presents s (k d) (m U) (m L) G)
    (high : Product s (k d) (m δ) (m U)) (w : ColumnValues F (k d) (m δ) (m L))
    (right : Presents s (k d) V (m L) R)
    (f : Factors G Q R) (lit : Literal f) {J : G.Cond → Prop} (gen : G.Ground J)
    (D : P.Context (h.pre (f.projection.project J))) :
    Regular D.mem (D.check B δ) ∧ BelowDC D.mem (D.check B δ) := by
  have C : Q.Context (f.projection.project J) := f.firstContext F gen
  have E : G.Context J := ⟨F.rows,F.sep,gen⟩
  have incl : ∀ p : P.Cond, h.pre (f.projection.project J) p →
      ∃ q : G.Cond, J q ∧ m p.val = q.val := by
    rintro p ⟨u,t,l⟩
    obtain ⟨q,e,a⟩ := lit (h.send p)
    exact ⟨q,gen.up ((a u).mpr l) t,(T.fixedConditions md keys v lower p).trans e.symm⟩
  obtain ⟨move,ev,elem,check⟩ := T.move.liftExtension B F D E b z incl
  have target := (C.base F).stageAt (C.checkOrdinal F _ T.high.1)
  exact jumpAt f h B F C D E lit T.high (F.stageAt T.high.1) T.range T.strong target
    (T.regularUp reg) (T.dcUp dc) big high left right lower reg dc T.low md rfl keys
    (T.permitted v) (T.coverColumns w) T.graph (elem.asTV (D.check B δ)) check
    (fun x => (ev x).symm) T.fixOrd T.larger

theorem jump (rich : Lift.Rich s) (md : r d δ) (reg : Regular r d) (dc : BelowDC r d)
    (keys : Product r d δ U) (v : ColumnValues B d δ L) (p : Presents r d U L P)
    (q : P.Cond) :
    ∃ H, ∃ D : P.Context H, H q ∧ Regular D.mem (D.check B δ) ∧ BelowDC D.mem (D.check B δ) := by
  obtain ⟨Q,G,h,b,z,left,big,low,high,w⟩ := T.images md keys v p
  obtain ⟨V,R,_,right,f,lit⟩ :=
    high.literalFactor low F.toSets (T.regularUp reg) T.high.1 T.larger big left
  obtain ⟨u,_,law⟩ := lit (h.send q)
  obtain ⟨J,gen,hit⟩ := rich G u
  have C : Q.Context (f.projection.project J) := f.firstContext F gen
  let D := h.context B.toSets C
  have inFilter : h.pre (f.projection.project J) q := ⟨u,hit,(law u).mp (G.order.refl _)⟩
  exact ⟨_,D,inFilter,T.jumpProduct md reg dc keys v p h b z left big high w right f lit gen D⟩

#print axioms jumpProduct
#print axioms jump
end Step
end LTF.CHOICE.Collapse
