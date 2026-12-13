import LTF.B.FromTape.IterateReverse
import LTF.B.FromTape.GraphTemplate

/-! The three slots used at the graph interface are 0, 1 and 2.
First move the independent binders out of those slots. Then use
capture-free substitutions on the entire checked implications. -/
namespace LTF.B.FromTape.Iterate.Low
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow)
open Body.Witness.Index (sound)

def strong (i : Nat) := fromB (B.X.natFm i)
def guard := conj (strong 0) (strong 1)
def raw := fromB GraphTemplate.plus
def target := fromB (B.ArithGraph.addition (j := 3) 0 1 2).body

private def outside := fromB (GraphTemplate.addZ 31 0 32 3)
private def args := conj (nat 31) (nat 0)

private def challenge : Arrow outside (fromB rawAdd) := sound rfl
private def introduce : Arrow (fromB rawAdd) outside := sound rfl

private def x : Arrow (nat 31) Plus.xArg :=
  specialize 0 31 Natural.towardsOriginal (by decide)

private def up : Arrow args (imp outside Assemble.implementation) := by
  let Δ := [outside,args]
  have h : Seq Δ args := Seq.top.weak
  have a := (Seq.mp.liftTree x).mp h.first
  have b := (Seq.mp.liftTree Natural.towardsOriginal).mp h.second
  have w : Seq Δ outside := Seq.top
  have z := (Seq.mp.liftTree challenge).mp w
  have d : Seq Δ Plus.source := a.pair (b.pair z)
  exact ((Seq.mp.liftTree Plus.convert).mp d).intro.intro.proof

private def down : Arrow Assemble.implementation (conj outside (nat 32)) := by
  have h : Seq [Assemble.implementation] Reverse.conclusion :=
    (Seq.mp.liftTree Reverse.result).mp Seq.top
  exact (((Seq.mp.liftTree introduce).mp h.first).pair h.second).intro.proof

private def move (p : Formula) := ((p.change 0 1).change 31 0).change 32 2

private structure Clear (p : Formula) : Prop where
  a : p.allowed 0 1 = true
  b : (p.change 0 1).allowed 31 0 = true
  c : ((p.change 0 1).change 31 0).allowed 32 2 = true

private theorem clearImp {p q : Formula} (a : Clear p) (b : Clear q) : Clear (imp p q) := by
  constructor <;> simp only [change,allowed,a.a,a.b,a.c,b.a,b.b,b.c,Bool.true_and]

private theorem clearPair {p q : Formula} (a : Clear p) (b : Clear q) : Clear (conj p q) := by
  constructor <;> simp only [conj,change,allowed,a.a,a.b,a.c,b.a,b.b,b.c,Bool.true_and]

private theorem clearArgs : Clear args := ⟨by decide,by decide,by decide⟩
private theorem clearOutside : Clear outside := ⟨by decide,by decide,by decide⟩
private theorem clearResult : Clear (nat 32) := ⟨by decide,by decide,by decide⟩
private theorem clearImplementation : Clear Assemble.implementation :=
  ⟨by decide,by decide,by decide⟩

private def lower {p : Formula} (s : Clear p) (d : Tree p) : Tree (move p) :=
  specialize 32 2 (specialize 31 0 (specialize 0 1 d s.a) s.b) s.c

private def project : Arrow (move Assemble.implementation) target := sound rfl
private def embed : Arrow target (move Assemble.implementation) := sound rfl

private theorem sameGuard : move args = guard := rfl
private theorem sameOutput : move (nat 32) = strong 2 := rfl
private theorem sameInput : move outside = raw := rfl

def forward : Tree (imp guard (imp raw target)) := by
  have d : Arrow (move args) (imp (move outside) (move Assemble.implementation)) :=
    lower (clearImp clearArgs (clearImp clearOutside clearImplementation)) up
  rw [sameGuard,sameInput] at d
  have h : Seq [raw,guard] guard := Seq.top.weak
  have k := ((Seq.mp.liftTree d).mp h).mp Seq.top
  exact ((Seq.mp.liftTree project).mp k).intro.intro.proof

def back : Tree (imp target (conj raw (strong 2))) := by
  have d : Arrow (move Assemble.implementation) (conj (move outside) (move (nat 32))) :=
    lower (clearImp clearImplementation (clearPair clearOutside clearResult)) down
  rw [sameInput,sameOutput] at d
  have h : Seq [target] (move Assemble.implementation) := (Seq.mp.liftTree embed).mp Seq.top
  exact ((Seq.mp.liftTree d).mp h).intro.proof

def reverse : Tree (imp guard (imp target raw)) := by
  have h : Seq [target,guard] (conj raw (strong 2)) := (Seq.mp.liftTree back).mp Seq.top
  exact h.first.intro.intro.proof

def natural : Tree (imp guard (imp raw (strong 2))) := by
  have h : Seq [raw,guard] guard := Seq.top.weak
  have k := ((Seq.mp.liftTree forward).mp h).mp Seq.top
  exact ((Seq.mp.liftTree back).mp k).second.intro.intro.proof

#check forward
#check reverse
#check natural
#print axioms forward
#print axioms reverse
#print axioms natural

end LTF.B.FromTape.Iterate.Low
