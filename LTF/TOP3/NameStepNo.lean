import LTF.TOP3.NameStepYes

/-! A failed step already identifies the two indices and both
output values. Each belongs to the current domain because it is
read off an actual entry of the proposed graph. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)
variable {B₀ : Binary} {N : Ternary}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (rule : Recipe L p v hd B₀ N x F)
include rule

theorem lastNo (i j b a : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (js : Load w (num b.val) (beta (S n))) (aslot : Load w (num a.val) (beta (F n)))
    (read : G.Reads mem c (beta (S n)) y) (bad : y ≠ beta (F (S n)))
    (hc : lt (afterValue N i j b a) d) :
    No (signs L p v hd) w (afterValue N i j b a) := by
  unfold afterValue at hc ⊢
  obtain ⟨u,e,r⟩ := install w (varLow hc) (y := y) ⟨gs.ok.1,(entryDepth read gs.ok.2).2⟩
  have ar := subLow hc
  apply f.everyNo hc e
  apply f.impliesNo ar
  · exact fun {_} step => (entryAnswer g hd f (B.ArithGraph.u j) (B.ArithGraph.u b) (B.ArithGraph.fresh m) (gs.alt e (apart j))
      (js.alt e (apart b)) r (argL ar)).1 read step
  exact fun {_} step => (rule.advance (B.ArithGraph.u i) (B.ArithGraph.u a) (B.ArithGraph.fresh m) (xs.alt e (apart i))
    (aslot.alt e (apart a)) r (argR ar)).2 bad step

theorem previousNo (i j a b : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (islot : Load w (num a.val) (beta n)) (js : Load w (num b.val) (beta (S n)))
    (early : G.Reads mem c (beta n) (beta (F n)))
    (read : G.Reads mem c (beta (S n)) y) (bad : y ≠ beta (F (S n)))
    (hc : lt (beforeValue N i j a b) d) :
    No (signs L p v hd) w (beforeValue N i j a b) := by
  unfold beforeValue at hc ⊢
  obtain ⟨u,e,r⟩ := install w (varLow hc) (y := beta (F n))
    ⟨gs.ok.1,(entryDepth early gs.ok.2).2⟩
  have ar := subLow hc
  apply f.everyNo hc e
  apply f.impliesNo ar
  · exact fun {_} step => (entryAnswer g hd f (B.ArithGraph.u j) (B.ArithGraph.u a) (B.ArithGraph.fresh m) (gs.alt e (apart j))
      (islot.alt e (apart a)) r (argL ar)).1 early step
  exact lastNo g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u j) (B.ArithGraph.u b) (B.ArithGraph.fresh m) (xs.alt e (apart i))
    (gs.alt e (apart j)) (js.alt e (apart b)) r read bad (argR ar)

theorem nextNo (i j a : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (islot : Load w (num a.val) (beta n))
    (early : G.Reads mem c (beta n) (beta (F n)))
    (read : G.Reads mem c (beta (S n)) y) (bad : y ≠ beta (F (S n)))
    (hc : lt (nextIndex N i j a) d) :
    No (signs L p v hd) w (nextIndex N i j a) := by
  unfold nextIndex at hc ⊢
  obtain ⟨u,e,r⟩ := install w (varLow hc) (y := beta (S n))
    ⟨gs.ok.1,(entryDepth read gs.ok.2).1⟩
  have ar := subLow hc
  apply f.everyNo hc e
  apply f.impliesNo ar
  · exact fun {_} step => (successorAt g hd f a.val m (islot.alt e (apart a)) r (argL ar)).1 rfl step
  exact previousNo g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u j) (B.ArithGraph.u a) (B.ArithGraph.fresh m)
    (xs.alt e (apart i)) (gs.alt e (apart j)) (islot.alt e (apart a)) r
    early read bad (argR ar)

theorem stepsNo (i j b : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (gs : Load w (num b.val) c) (bad : ¬ Advances F k c)
    (hc : lt (label (B.ArithGraph.steps N i j b)) d) :
    No (signs L p v hd) w (label (B.ArithGraph.steps N i j b)) := by
  rw [stepsLabel,oldIndex] at hc ⊢
  obtain ⟨n,y,lo,early,read,fail⟩ := stepFails bad
  obtain ⟨u,e,r⟩ := install w (varLow hc) (y := beta n)
    ⟨gs.ok.1,(entryDepth early gs.ok.2).1⟩
  have ar := subLow hc
  apply f.everyNo hc e
  apply f.impliesNo ar
  · exact fun {_} step => (outMem g hd (argL ar) r (ys.alt e (apart j))).1
      (H6.Names.comparable.mpr (.inr ⟨rfl,lo⟩)) step
  exact nextNo g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u b) (B.ArithGraph.fresh m) (xs.alt e (apart i))
    (gs.alt e (apart b)) r early read fail (argR ar)

#print axioms stepsNo
end LTF.TOP3.Command.Names.Recursion
