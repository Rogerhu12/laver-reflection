import LTF.DESCENT.Orbit
import LTF.TOP3.Matrix

/-! One common pair of ranks and one action for all indices up to
the last required iterate. The language and both full tables still
range over all internal widths. -/
namespace LTF.DESCENT.World.NumberOps
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.TOP3.Critical
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} (k : w.NumberOps)
open LTF.B.ArithGraph (InOmega)

structure Motion (m : M) where
  left : X
  right : X
  src : X
  dst : X
  graph : X
  moved : X
  band : X → X → Prop
  limits : G.Limit w.mem left ∧ G.Limit w.mem right
  above : ∃ z, w.mem z left ∧ ∀ i, w.mem i z ↔ InOmega w.mem i
  order : w.mem left right
  levels : Rank.Stage w.mem left src ∧ Rank.Stage w.mem right dst
  maps : FiniteGraph.Maps w.mem graph src dst
  tables : TOP3.Matrix.Widths w.mem graph src dst
  first : First w.mem left graph moved
  detect : Definable₂ (fun i v => band (w.read i) (w.read v))
  init : band (k.number (num 0)) moved
  step : Advance w.mem (k.number m) left graph band

variable {k} {m n : M} (a : k.Motion m)

theorem Motion.down (a : k.Motion m) (h : le n m) :
    Advance w.mem (k.number n) a.left a.graph a.band :=
  fun i hi => a.step i (k.monotone h i hi)

theorem Motion.fields (a : k.Motion m) (put : Adjoin w.mem) (h : le n m) :
    TOP3.Matrix.Fields w.mem (k.number n) a.left a.right a.src a.dst a.graph :=
  ⟨k.natural n,a.limits.1,a.limits.2,a.above,a.order,a.levels.1,a.levels.2,
    a.maps,a.tables,k.chain n put a.first a.detect a.init (a.down h)⟩

theorem Motion.valid (a : k.Motion m) (put : Adjoin w.mem) (h : le n m)
    {c : M} (check : Runs (B.Raw.instanceCode B.embedding) n c) : w.Valid c := by
  obtain ⟨u,hu⟩ := k.total n
  have name := k.value hu
  obtain ⟨p,q,st,p0,_⟩ := hu
  rw [Dial.instanceEq st check]
  intro e
  rw [w.bindAt]
  refine ⟨k.number n,?_,?_⟩
  · exact (p0 _).mpr ((w.here _ _ _).trans name)
  · apply (w.standard B.embedding.body _).mpr
    apply TOP3.Matrix.holdsOfFields (l := a.left) (t := a.right) (V := a.src)
      (W := a.dst) (e := a.graph)
    change TOP3.Matrix.Fields w.mem (w.value _ (num 0)) _ _ _ _ _
    rw [w.here]
    exact a.fields put h

end LTF.DESCENT.World.NumberOps
