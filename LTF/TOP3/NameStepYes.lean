import LTF.TOP3.NameStepForm

/-! At a true graph, both entries in a challenged recursion step
have the prescribed values. The graph and all numerical parameters
are carried through each universal binder. -/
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

theorem lastYes (i j b a : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (js : Load w (num b.val) (beta (S n))) (aslot : Load w (num a.val) (beta (F n)))
    (tab : TableOf F k c) (hc : lt (afterValue N i j b a) d) :
    Yes (signs L p v hd) w (afterValue N i j b a) := by
  let D := (naturalTest L p d (num i.val) x).both
    ((tableTest L p d (num j.val) F k).both
      ((naturalTest L p d (num b.val) (S n)).both (naturalTest L p d (num a.val) (F n))))
  unfold afterValue at hc ⊢
  apply f.everyYes (D := D) hc ⟨xs,⟨c,gs,tab⟩,js,aslot⟩
  intro w u own hit
  have x₀ : Load w (num i.val) (beta x) := own.1
  have y₀ : Load w (num b.val) (beta (S n)) := own.2.2.1
  have a₀ : Load w (num a.val) (beta (F n)) := own.2.2.2
  obtain ⟨c,g₀,t⟩ := own.2.1
  obtain ⟨y,s⟩ := get u (varLow hc)
  have ar := subLow hc
  have e := entryAnswer g hd f (B.ArithGraph.u j) (B.ArithGraph.u b) (B.ArithGraph.fresh m)
    (g₀.alt hit (apart j)) (y₀.alt hit (apart b)) s (argL ar)
  apply f.impliesYes ar e
  intro entry
  exact fun {_} step => (rule.advance (B.ArithGraph.u i) (B.ArithGraph.u a) (B.ArithGraph.fresh m) (x₀.alt hit (apart i))
    (a₀.alt hit (apart a)) s (argR ar)).1 (t.read entry) step

theorem previousYes (i j a b : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (islot : Load w (num a.val) (beta n)) (js : Load w (num b.val) (beta (S n)))
    (tab : TableOf F k c) (hc : lt (beforeValue N i j a b) d) :
    Yes (signs L p v hd) w (beforeValue N i j a b) := by
  let D := (naturalTest L p d (num i.val) x).both
    ((tableTest L p d (num j.val) F k).both
      ((naturalTest L p d (num a.val) n).both (naturalTest L p d (num b.val) (S n))))
  unfold beforeValue at hc ⊢
  apply f.everyYes (D := D) hc ⟨xs,⟨c,gs,tab⟩,islot,js⟩
  intro w u own hit
  have x₀ : Load w (num i.val) (beta x) := own.1
  have y₀ : Load w (num b.val) (beta (S n)) := own.2.2.2
  have a₀ : Load w (num a.val) (beta n) := own.2.2.1
  obtain ⟨c,g₀,t⟩ := own.2.1
  obtain ⟨y,s⟩ := get u (varLow hc)
  have ar := subLow hc
  have e := entryAnswer g hd f (B.ArithGraph.u j) (B.ArithGraph.u a) (B.ArithGraph.fresh m)
    (g₀.alt hit (apart j)) (a₀.alt hit (apart a)) s (argL ar)
  apply f.impliesYes ar e
  intro entry
  rw [t.read entry] at s
  exact lastYes g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u j) (B.ArithGraph.u b) (B.ArithGraph.fresh m)
    (x₀.alt hit (apart i)) (g₀.alt hit (apart j)) (y₀.alt hit (apart b)) s t (argR ar)

theorem nextYes (i j a : Fin m)
    (xs : Load w (num i.val) (beta x)) (gs : Load w (num j.val) c)
    (islot : Load w (num a.val) (beta n))
    (tab : TableOf F k c) (hc : lt (nextIndex N i j a) d) :
    Yes (signs L p v hd) w (nextIndex N i j a) := by
  let D := (naturalTest L p d (num i.val) x).both
    ((tableTest L p d (num j.val) F k).both (naturalTest L p d (num a.val) n))
  unfold nextIndex at hc ⊢
  apply f.everyYes (D := D) hc ⟨xs,⟨c,gs,tab⟩,islot⟩
  intro w u own hit
  have x₀ : Load w (num i.val) (beta x) := own.1
  have a₀ : Load w (num a.val) (beta n) := own.2.2
  obtain ⟨c,g₀,t⟩ := own.2.1
  obtain ⟨y,s⟩ := get u (varLow hc)
  have ar := subLow hc
  have e := successorAt g hd f a.val m (a₀.alt hit (apart a)) s (argL ar)
  apply f.impliesYes ar e
  intro eq
  rw [eq] at s
  exact previousYes g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u j) (B.ArithGraph.u a) (B.ArithGraph.fresh m)
    (x₀.alt hit (apart i)) (g₀.alt hit (apart j)) (a₀.alt hit (apart a)) s t (argR ar)

theorem stepsYes (i j b : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (gs : Load w (num b.val) c) (tab : TableOf F k c)
    (hc : lt (label (B.ArithGraph.steps N i j b)) d) :
    Yes (signs L p v hd) w (label (B.ArithGraph.steps N i j b)) := by
  let D := (naturalTest L p d (num i.val) x).both
    ((tableTest L p d (num b.val) F k).both (naturalTest L p d (num j.val) k))
  rw [stepsLabel,oldIndex] at hc ⊢
  apply f.everyYes (D := D) hc ⟨xs,⟨c,gs,tab⟩,ys⟩
  intro w u own hit
  have x₀ : Load w (num i.val) (beta x) := own.1
  have y₀ : Load w (num j.val) (beta k) := own.2.2
  obtain ⟨c,g₀,t⟩ := own.2.1
  obtain ⟨y,s⟩ := get u (varLow hc)
  have ar := subLow hc
  have e := outMem g hd (argL ar) s (y₀.alt hit (apart j))
  apply f.impliesYes ar e
  intro mem
  obtain ⟨n,_,eq⟩ := (H6.History.below ..).mp mem
  rw [eq] at s
  exact nextYes g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u b) (B.ArithGraph.fresh m)
    (x₀.alt hit (apart i)) (g₀.alt hit (apart b)) s t (argR ar)

#print axioms stepsYes
end LTF.TOP3.Command.Names.Recursion
