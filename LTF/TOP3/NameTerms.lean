import LTF.TOP3.NameSetup

/-! The term clauses follow the actual head being checked.
The output and work names are arbitrary model elements. -/
namespace LTF.TOP3.Command.Names.Decode
open LTF.A.Model LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.I.Translate.Internal (Fresh high emptyAt bin succAt opAt wrap)
open LTF.TOP3.Signs (available freshBound nextFresh leftFresh rightFresh)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
variable {σ τ η H ℓ X n r : M} {T : Table σ τ}
variable {J : Setup T η H ℓ X n r}

theorem termZero (d j z : M) : TermOK J (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro a _ hz
  exact ⟨num 0,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩),
    zeroGraph J.read J.high J.logic hz⟩

theorem termVariable (i l j z : M) :
    TermOK J (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro a da _
  have hi := lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i))
  obtain ⟨v,entry⟩ := get_of_drop da hi
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,entry⟩)),
    variableGraph J.read J.high entry l z⟩

theorem TermOK.succ (child : TermOK J x d (S j) (high j) p) :
    TermOK J (node 2 x (num 0)) d j z (succAt j z p) := by
  intro a da hz
  have h := freshBound hz
  obtain ⟨v,ev,g⟩ := child a da (nextFresh h)
  refine ⟨S v,?_,successorGraph J.read J.high J.logic J.growth h hz g⟩
  exact joinSteps ev ev (fun _ l _ => .inr (.inr ⟨l,.inl ⟨rfl,rfl⟩⟩))

private theorem binaryTerm (tag : Nat) (g : B.ArithGraph.Ternary) (f : M → M → M)
    (kernel : Kernel J.chain.series J.base r J.high g f)
    (close : ∀ {u x y : M}, Fits u x → Fits u y → Fits (S u) (f x y))
    (step : ∀ (a v w : M) (R : M → M → Prop), R x v → R y w →
      TStep R a (node tag x y) (f v w) x y v w)
    (left : TermOK J x d (S (S j)) (high j) p)
    (right : TermOK J y d (S (S j)) (high (S j)) q) :
    TermOK J (node tag x y) d j z (opAt g j z p q) := by
  intro a da hz
  have h := freshBound hz
  obtain ⟨v,ev,gv⟩ := left a da (leftFresh h)
  obtain ⟨w,ew,gw⟩ := right a da (rightFresh h)
  exact ⟨_,joinSteps ev ew (step a v w),
    operationGraph J.read J.high J.logic J.growth kernel close h hz gv gw⟩

variable (K : Kernels J.chain.series J.base r J.high)
include K

theorem plus (l : TermOK J x d (S (S j)) (high j) p)
    (r : TermOK J y d (S (S j)) (high (S j)) q) :
    TermOK J (node 3 x y) d j z (opAt B.ArithGraph.addition j z p q) :=
  binaryTerm 3 _ _ K.plus (fun a b => a.add b)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inl ⟨rfl,rfl⟩⟩⟩)) l r

theorem times (l : TermOK J x d (S (S j)) (high j) p)
    (r : TermOK J y d (S (S j)) (high (S j)) q) :
    TermOK J (node 4 x y) d j z (opAt B.ArithGraph.multiplication j z p q) :=
  binaryTerm 4 _ _ K.times (fun a b => a.mul b)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)) l r

theorem power (l : TermOK J x d (S (S j)) (high j) p)
    (r : TermOK J y d (S (S j)) (high (S j)) q) :
    TermOK J (node 5 x y) d j z (opAt B.ArithGraph.exponentiation j z p q) :=
  binaryTerm 5 _ _ K.power (fun a b => a.pow b)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)) l r

#print axioms termVariable
#print axioms TermOK.succ
#print axioms power
end LTF.TOP3.Command.Names.Decode
