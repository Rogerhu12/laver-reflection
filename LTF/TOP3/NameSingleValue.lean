import LTF.TOP3.NameSingleIndex

/-! Decide the inner universal. A counterexample to uniqueness
can be chosen among the entries of the current graph, at the
current time. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o m : M} {F : M → M}
namespace Recursion

def uniqueCode (a b e : M) := quant b (arrow e (equal b a))
def oneCode (a b q e : M) := existsC a (conj q (uniqueCode a b e))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem uniqueAnswer (ib : i ≠ b) (jb : j ≠ b) (ab : a ≠ b)
    (read : EntryKey L p v hd i j b e)
    (ta : Load w i c) (tb : Load w j x) (tc : Load w a y)
    (hc : lt (uniqueCode a b e) d) :
    Out (signs L p v hd) (uniqueCode a b e) w (UniqueValue c x y) := by
  unfold uniqueCode at hc ⊢
  have inner := subLow hc
  constructor
  · intro yes z step
    let D := uniqueTest L p d i j a
    have old : D w := ⟨_,_,_,ta,tb,tc,yes⟩
    apply Test.after step (allCost ..)
    intro v fwd
    apply f.allYesAt hc fwd old
    rintro r u v' move ⟨c,x,y,A,B,C,good⟩ hit
    obtain ⟨t,q⟩ := get u (varLow hc)
    have rd := read (A.alt hit ib) (B.alt hit jb) q (argL inner)
    have eq := outEq g hd (argR inner) q (C.alt hit ab)
    exact (f.outImp inner rd (fun _ => eq)).1 (good t) move
  intro bad z step
  have fail : ∃ t, G.Reads mem c x t ∧ t ≠ y := by
    apply Classical.byContradiction
    intro none
    exact bad (fun t e => Classical.byContradiction fun n => none ⟨t,e,n⟩)
  obtain ⟨t,me,ne⟩ := fail
  have ok := (entryDepth me ta.ok.2).2
  obtain ⟨u,hit,q⟩ := install (y := t) w (varLow hc) ⟨ta.ok.1,ok⟩
  have rd := read (ta.alt hit ib) (tb.alt hit jb) q (argL inner)
  have eq := outEq g hd (argR inner) q (tc.alt hit ab)
  apply Test.after step (allCost ..)
  intro v fwd
  apply f.allNoAt hc fwd hit
  intro z move
  exact (f.outImp inner rd (fun _ => eq)).2 (fun h => ne (h me)) move

theorem oneAnswer (ia : i ≠ a) (ja : j ≠ a)
    (ib : i ≠ b) (jb : j ≠ b) (ab : a ≠ b)
    (r₁ : EntryKey L p v hd i j a q) (r₂ : EntryKey L p v hd i j b e)
    (ta : Load w i c) (tb : Load w j x) (hc : lt (oneCode a b q e) d) :
    Out (signs L p v hd) (oneCode a b q e) w (HasOne c x) := by
  unfold oneCode at hc ⊢
  have inner := (exLow hc).2
  obtain ⟨low,hi⟩ := conjLow inner
  constructor
  · rintro ⟨y,me,one⟩ z step
    apply f.witnessAt hc step
    intro u l
    have a' := ta.stable l
    have ok := (entryDepth me a'.ok.2).2
    obtain ⟨v,hit,q⟩ := install (y := y) u (exLow hc).1 ⟨a'.ok.1,ok⟩
    have A := a'.alt hit ia
    have B := (tb.stable l).alt hit ja
    have rd := r₁ A B q low
    have un := uniqueAnswer g hd f ib jb ab r₂ A B q hi
    refine ⟨_,hit,?_⟩
    intro z move
    exact (f.outBoth inner rd (fun _ => un)).1 ⟨me,one⟩ move
  intro bad z step
  let D := failedTest L p d i j
  have old : D w := ⟨_,_,ta,tb,bad⟩
  apply f.forbidAt hc step old
  rintro r u v' move ⟨c,x,A,B,no⟩ hit
  obtain ⟨y,t⟩ := get u (exLow hc).1
  have rd := r₁ (A.alt hit ia) (B.alt hit ja) t low
  have un := uniqueAnswer g hd f ib jb ab r₂ (A.alt hit ia) (B.alt hit ja) t hi
  exact (f.outBoth inner rd (fun _ => un)).2 (fun h => no ⟨y,h⟩) move

#print axioms oneAnswer
end Recursion
end LTF.TOP3.Command.Names
