import LTF.CHOICE.Scope
import LTF.CHOICE.TapeSeparation
import LTF.CHOICE.Readback
import LTF.CHOICE.FirstRegular
import LTF.DESCENT.NumberComparison

/-! A sequence indexed by an arbitrary member of the PA model. Its
supporting graph is an object of the ground model. Only values at
indices up to and including the endpoint will be used. -/
namespace LTF.CHOICE
open G A.Model DESCENT TOP3.Separator
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i j : M}

structure Orbit (w : World M X) (k : w.NumberOps) (d : M) where
  D : TapeModel.Data M X w.mem
  named : ∀ i, D.read i = w.read i
  l : X
  t : X
  V : X
  W : X
  f : X
  E : RankEmbedding D l t V W f
  u : X
  run : MapsTo w.mem u (k.number (S d)) l
  point : M → X
  value : ∀ i, le i d → Reads w.mem u (k.number i) (point i)
  start : Obj w.mem V
  beginAt : point (num 0) = start.val
  first : E.First start
  step : ∀ i, lt i d → Reads w.mem f (point i) (point (S i))

namespace Orbit

theorem existsOf (ground : Base w.mem) (inf : ∃ t, InductiveSet w.mem t)
    (e : Scheme.Embeds w.mem (k.number d)) : Nonempty (Orbit w k d) := by
  obtain ⟨_,o,l,t,nat,lim,high,large,up,V,W,f,L,R,elm,crit⟩ := e
  have numbers (x : X) := (nat x).trans (naturalIff ground inf x)
  let D : TapeModel.Data M X w.mem :=
    { toNaming := w.toNaming
      edge := w.memDef
      base := ground
      omega := o
      natural := numbers
      coding := TOP2.internalCoding lim (Scheme.stageIff.mpr L)
        (fun x h => (numbers x).mp h) (fun {_ _} => ground.ext _ _) ground.rows
          ground.power ground.separationValid }
  have E : RankEmbedding D l t V W f := ⟨lim,high,up,large,L,R,elm⟩
  obtain ⟨dom,u,s,g,⟨z,a,empty,read,ord,ne,fix⟩,move⟩ := crit
  have eq := ground.ext dom (k.number (S d)) fun x => (s x).trans (k.increase d x).symm
  have eq₀ := ground.ext z (k.number (num 0)) fun x => iff_of_false (empty x) (k.first x)
  subst dom z
  have copy := w.numberCopy k (TOP3.Critical.adjoin ground.rows)
  have all (i : M) : ∃ y, le i d → Reads w.mem u (k.number i) y := by
    by_cases h : le i d
    · obtain ⟨y,p,_⟩ := g.2.1 _ ((copy.order i (S d)).mpr (lt_succ.mpr h))
      exact ⟨y,fun _ => p⟩
    exact ⟨a,fun l => (h l).elim⟩
  let point := fun i => Classical.choose (all i)
  have value (i : M) (h : le i d) : Reads w.mem u (k.number i) (point i) :=
    Classical.choose_spec (all i) h
  have small := g.2.2 _ _ read
  let b : Obj w.mem V := ⟨a,D.ordinalBelow lim.1 L small⟩
  refine ⟨⟨D,fun _ => rfl,l,t,V,W,f,E,u,g,point,value,b,
    Collapse.single g (value _ (zero_le d)) read,⟨small,ord,ne,fix⟩,?_⟩⟩
  intro i m
  obtain ⟨j,x,y,h,r,q,jump⟩ := move _ ((copy.order i d).mpr m)
  have eqj := ground.ext j (k.number (S i)) fun v => (h v).trans (k.increase i v).symm
  subst j
  rw [Collapse.single g r (value _ (le_of_lt m)),
    Collapse.single g q (value _ (succ_le_of_lt m))] at jump
  exact jump

variable (O : Orbit w k d)

theorem below (h : le i d) : w.mem (O.point i) O.l :=
  O.run.2.2 _ _ (O.value i h)

def atLevel (i : M) (h : le i d) : Obj w.mem O.V :=
  ⟨O.point i,O.D.ordinalBelow O.E.src.1 O.E.left (O.below h)⟩

theorem shifted (h : lt i d) :
    (O.E.move (O.atLevel i (le_of_lt h))).val = O.point (S i) :=
  (O.E.read _).mp (O.step i h)

theorem induct {Q : X → Prop} (q : TypedPure w.mem id Q) (b : Q O.start.val)
    (s : ∀ i, lt i d → Q (O.point i) → Q (O.point (S i))) {j : M} (h : le j d) :
    Q (O.point j) := by
  let R := fun x => ∃ y, Reads w.mem O.u x y ∧ Q y
  have p : TypedPure w.mem id R := by
    unfold R
    apply TypedPure.ex
    apply TypedPure.both (TypedPure.reads (.param O.u) (.wk .root) .top)
    exact Collapse.pureSubst q (v := Prod.fst) (by
      intro v a
      cases SlotVar.simple a with
      | root => exact .top
      | param x => exact .param x)
  obtain ⟨B,g⟩ := O.D.base.sep R p (k.number (S d))
  have copy := w.numberCopy k (TOP3.Critical.adjoin O.D.base.rows)
  have test (i : M) (m : le i d) : w.mem (k.number i) B ↔ Q (O.point i) := by
    rw [g]
    constructor
    · rintro ⟨_,x,r,t⟩
      exact Collapse.single O.run r (O.value i m) ▸ t
    exact fun t => ⟨(copy.order ..).mpr (lt_succ.mpr m),_,O.value i m,t⟩
  let P := fun i => le i d → w.mem (k.number i) B
  have defP : Definable P := by
    have t := k.containsDef B
    unfold P Definable
    apply dp_imp
    · unfold le S
      definable
    exact t
  apply (test j h).mp
  suffices P j from this h
  apply induction_on j defP
  · intro m
    exact (test _ m).mpr (O.beginAt.symm ▸ b)
  intro i ih m
  have l := lt_of_lt_of_le (lt_succ_self i) m
  exact (test _ m).mpr (s i l ((test _ (le_of_lt l)).mp (ih (le_of_lt l))))

#print axioms existsOf
#print axioms induct
end Orbit
end LTF.CHOICE
