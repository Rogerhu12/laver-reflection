import LTF.DESCENT.UnionRead

/-! Interpret the two directions of the actual union biconditional.
The inner existential gets its own assignment. Its two positive
atoms are compared at exactly that assignment. -/
namespace LTF.DESCENT.Flat
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity hiding Assign finite
open LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w u o : Assign c g p d}

open LTF.TOP3.Command.Heredity.Unique
open Names (holds)

def body (i k r : M) := conj (holds r i) (holds k r)
def clause (i j k r : M) := iffC (holds k j) (existsC r (body i k r))
def formula (i j k r : M) := quant i (existsC j (quant k (clause i j k r)))

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem forward (low : lt (arrow (holds k j) (existsC r (body i k r))) d)
    (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) (kr : k ≠ r)
    (source : Env.At d b w.arg i a) (rep : Stored w a y)
    (orig : trackName w rep.1 j k u) (step : Point.Step (num 5) u o) :
    (verdict c g p v hi (arrow (holds k j) (existsC r (body i k r)))).pos o := by
  rw [numeral 4] at step
  apply (logic.imp low).abstracted (P := trackName w rep.1 j k) _ step orig
  rintro b₀ b₁ path ⟨⟨q,tr⟩,yes,no⟩
  obtain ⟨z,atZ⟩ := Env.Good.get b₀.valid (Names.lhs (j := 1) j (argL low))
  have hit := (fullMem (w := b₀) tbl hi (argL low) atZ tr.value).1.mp yes
  obtain ⟨x,first,second⟩ := decode rep (Env.Good.ok w.valid source) tr hit
  have atA := tr.kept _ ij ik _ source
  have valid := child g p (Env.Good.ok b₀.valid atA) first
  have l := exLow (argR low)
  obtain ⟨f,good,off,atX⟩ := Env.install (finite g p) b₀.valid l.1 valid
  let m : Assign c g p d := ⟨b₀.col,b₀.time,f,b₀.bound,b₀.src,b₀.front,good⟩
  have alt : Alt r b₀ m := ⟨rfl,rfl,off⟩
  apply (verdict c g p v hi _).reject.clash _ ((verdict c g p v hi _).neg.stable path no)
  apply logic.exLater (k := 2) (argR low) path alt
  intro z' e
  apply logic.andYes l.2 e
  · exact fullEdge (w := m) tbl hi (conjLow l.2).1 atX ((off _ ir _).mp atA) first
  exact (fullMem (w := m) tbl hi (conjLow l.2).2 ((off _ kr _).mp atZ) atX).1.mpr second

theorem backward (low : lt (arrow (existsC r (body i k r)) (holds k j)) d)
    (high : lt (S (S (num 0))) H)
    (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) (kr : k ≠ r)
    (source : Env.At d b w.arg i a) (rep : Stored w a y)
    (orig : trackName w rep.1 j k u) (step : Point.Step (num 6) u o) :
    (verdict c g p v hi (arrow (existsC r (body i k r)) (holds k j))).pos o := by
  let D := trackName w rep.1 j k
  let f := verdict c g p v hi
  let N := (f (holds k j)).neg
  let A := Unique.project r (D.both N)
  have deny : Closes (num 0) ((A.both (f (holds r i)).pos).both (f (holds k r)).pos) := by
    rintro m _ _ ⟨⟨⟨b₀,alt,⟨q,tr⟩,no⟩,yes⟩,hit⟩
    obtain ⟨z,atZ⟩ := Env.Good.get b₀.valid (Names.lhs (j := 1) j (argR low))
    obtain ⟨x,atX⟩ := Env.Good.get m.valid (exLow (argL low)).1
    have l := conjLow (exLow (argL low)).2
    have atA := (alt.2.2 _ ir _).mpr (tr.kept _ ij ik _ source)
    have first := (fullMem (w := m) tbl hi l.1 atX atA).1.mp yes
    have second := (fullMem (w := m) tbl hi l.2 ((alt.2.2 _ kr _).mpr atZ) atX).1.mp hit
    rw [alt.2.1] at first second
    exact reply rep (Env.Good.ok w.valid source) tr high first second
      ((fullMem (w := b₀) tbl hi (argR low) atZ tr.value).2.mp no)
  have stop : Closes (num 5) ((D.both N).both (f (existsC r (body i k r))).pos) := by
    rw [numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
    apply logic.denySome (A := A) (argL low)
    · intro _ _ t e
      exact ⟨_,Unique.reverse e,t⟩
    intro b₀ b₁ path bad
    exact logic.rejectConjunction (exLow (argL low)).2 deny path bad
  rw [numeral 5] at step
  apply (logic.imp low).abstracted (P := D) _ step orig
  intro _ _ path h
  exact stop path ⟨⟨h.1,h.2.2⟩,h.2.1⟩

#print axioms forward
#print axioms backward
end LTF.DESCENT.Flat
