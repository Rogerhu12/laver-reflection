import LTF.TOPQUOT.Omega

/-! The ordinal properties used below follow by induction on the
internal omega cut out of the retained row. In particular there is
no assumption that the outer model enumerates just those elements. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2 (Describes Predicate)
open LTF.B.ArithGraph (InOmega AtMost)
open LTF.B.Fm (Holds setAt lt_bound holds_congr)

theorem cutAt {w : World M X} (s : Slicing w) {P : X → Prop}
    (p : B.Fm) (θ : Nat → X) (read : ∀ x, Holds w.mem (setAt θ 0 x) p ↔ P x) :
    G.Slice w.mem P := by
  obtain ⟨e,_,eq⟩ := fill w (fun _ => True) trivial θ (fun _ => trivial) (p.bound id)
  apply s
  refine ⟨num p.code,e,num 0,wfNumeral p,?_⟩
  intro x
  rw [World.atSlot,w.standard,w.changeAt]
  refine Iff.trans ?_ (read x)
  apply holds_congr
  intro i hi
  by_cases same : i = 0
  · simp [setAt,same]
  simp only [setAt,same,ite_false]
  exact eq i (lt_bound id hi)

theorem sliceTest {w : World M X} (s : Slicing w) {n : Nat} {P : Predicate n}
    (t : Describes n P) (θ : Nat → X) :
    G.Slice w.mem (fun x => P X w.mem (fun i => setAt θ 0 x i)) :=
  cutAt s t.code.body θ (fun _ => t.eval X w.mem _)

def natTest {n : Nat} (i : Fin n) : Describes n (fun _ r v => InOmega r (v i)) :=
  ⟨B.ArithGraph.natural i,fun _ _ _ => B.ArithGraph.holds_natural i⟩

def allNatTest : Describes 1 (fun _ r v => ∀ y, r y (v 0) → InOmega r y) := by
  apply Describes.all
  exact .imp (.mem 1 0) (natTest 1)

theorem natCut {w : World M X} (s : Slicing w) : G.Slice w.mem (InOmega w.mem) :=
  sliceTest s (natTest (n := 1) 0) (fun _ => w.read (num 0))

namespace Kit
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) {i j k : M}

theorem digitInd {P : L.Sets → Prop} (cut : G.Slice L.world.mem P)
    (base : P (L.label A.zero))
    (step : ∀ i, L.Digit A i → P (L.label i) → P (L.label (A.succ i)))
    {x : L.Sets} (hx : InOmega L.world.mem x) : P x :=
  L.omegaInduction A cut base step hx (natCut L.ambient.cut)

include A in
theorem omegaDown {x y : L.Sets} (hx : InOmega L.world.mem x) (hy : L.world.mem y x) :
    InOmega L.world.mem y := by
  let P := fun a => ∀ b, L.world.mem b a → InOmega L.world.mem b
  have s : G.Slice L.world.mem P :=
    sliceTest L.ambient.cut allNatTest (fun _ => L.label A.zero)
  have base : P (L.label A.zero) := fun b hb => (L.emptyLabel A b hb).elim
  refine L.digitInd A s base ?_ hx y hy
  intro i hi ih b hb
  rcases (L.succLabel A hi.1 hi.2.1 b).mp hb with h|rfl
  · exact ih b h
  exact hi.2.2

include A in
theorem omegaClosed {x : L.Sets} (hx : InOmega L.world.mem x) : G.Closed L.world.mem x := by
  have s : G.Slice L.world.mem (G.Closed L.world.mem) :=
    sliceTest L.ambient.cut (TOP2.Branch.Merge.closedTest (m := 1) 0) (fun _ => L.label A.zero)
  have base : G.Closed L.world.mem (L.label A.zero) := fun b hb => (L.emptyLabel A b hb).elim
  refine L.digitInd A s base ?_ hx
  intro i hi ih b hb z hz
  have row := L.succLabel A hi.1 hi.2.1
  apply (row z).mpr
  left
  rcases (row b).mp hb with h|rfl
  · exact ih _ h _ hz
  exact hz

theorem digitDown (hi : L.Digit A i) (hj : D.R j i) : L.Digit A j := by
  have ok := L.retainedOf hi.2.1 hj
  have m := (L.memLabel hi.2.1 (L.label j)).mpr ⟨j,hj,rfl⟩
  exact ⟨A.down i j hi.1 hj,ok,L.omegaDown A hi.2.2 m⟩

#print axioms digitDown
#print axioms omegaClosed
end Kit
end LTF.TOPQUOT
