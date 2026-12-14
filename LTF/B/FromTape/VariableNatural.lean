import LTF.B.FromTape.VariableWalk

/-! An opened variable denotes a natural set. The environment contains
the guard of the level read by that variable. Pass it along equality
using the actual replacement axiom, then localize the new result. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal impS)
open Translate.Graph (natZ)
open Translate (high)
open Natural (localized)
open Fresh (Shift)
variable {M : Type} [Ops M] [IsPA M] {C z j y d l a b r t u k i : M}

private theorem through (p : ChangeNames r t a b) (lo : lt i r) (hi : lt r t) :
    ChangeNames r t (Source.allS i a) (Source.allS i b) :=
  p.all (Change.diff lo) (fun e => (Change.diff (lt_trans lo hi) e).elim)

private theorem replaceGuard (low : lt (S (S (S k))) r) (rt : lt r t) :
    ChangeNames r t (natZ r k) (natZ t k) := by
  have c := lt_trans (lt_succ_self (S (S k))) low
  have b := lt_trans (lt_succ_self (S k)) c
  have a := lt_trans (lt_succ_self k) b
  have hold {i : M} (h : lt i r) : Source.Change r t i i := .inr ⟨Change.diff h,rfl⟩
  have base := (ChangeNames.memF (hold b) (hold a)).conj
    (through (ChangeNames.memF (hold c) (hold b)).neg c rt)
  have start := base.ex (Change.diff b) (Change.diff (lt_trans b rt))
  have left := ChangeNames.memF (hold low) (hold c)
  have right := (ChangeNames.memF (hold low) (hold b)).neg.imp
    (ChangeNames.eqF (hold low) (hold b))
  have nextStep := through ((left.imp right).conj (right.imp left)) low rt
  have entry := (ChangeNames.memF (hold c) (hold a)).conj nextStep
  have step := through ((ChangeNames.memF (hold b) (hold a)).imp
    (entry.ex (Change.diff c) (Change.diff (lt_trans c rt)))) b rt
  have move : Source.Change r t r t := .inl ⟨rfl,rfl⟩
  exact through ((start.conj step).imp (ChangeNames.memF move (hold a))) a rt

theorem Guarded.move (g : Guarded C r) (rt : lt r t) : Under C (equal t r) (Natural.localized t) := by
  obtain ⟨k,lo,bound,h⟩ := g
  have test := (Change.compareGuard (lt_trans lo rt) (lt_trans bound rt)).1
  have p := (replaceGuard bound rt).rename
  have ax := Logical.replaceRule (WellFormed.fromForm h.2.1) p.1 p.2
  have e := Syntax.eqF r t
  have w := Syntax.imp e (Syntax.imp h.2.1 test.1)
  have input : Local [equal r t,C] (natZ r k) :=
    .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) (.weak _ (.hyp h.1))
  have out : Local [equal r t,C] (natZ t k) :=
    .mp (.mp (.leaf w (Prov.ax ax w)) (.hyp e)) input
  have m : Under C (equal r t) (natZ t k) :=
    ⟨h.1,Syntax.imp e test.1,(Local.discharge h.1 (Local.discharge e out)).closed⟩
  exact m.trim (Paired.symmetry t r).1 test

theorem variableNatural (room : Paired.Room d z j y) (hl : lt l d)
    (h : Run d (equal z l) (equal (high l) (high y)) C a b)
    (p : Shift z t a u) : Under C u (Natural.localized t) := by
  obtain ⟨r,rz,_,rfl,_,g⟩ := variableImages room hl h
  have rt : lt r t := lt_trans (lt_trans (fst_lt_pair _ _)
    (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) p.view.1
  have hit : Source.Change z t z t := .inl ⟨rfl,rfl⟩
  have stay : Source.Change z t r r := .inr ⟨(Change.diff rz).symm,rfl⟩
  rw [Change.Result.eqF hit stay _ p]
  exact g.move rt

#check variableNatural
#print axioms variableNatural
end LTF.B.FromTape.Witness.Walk
