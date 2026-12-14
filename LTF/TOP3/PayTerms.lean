import LTF.TOP3.PayDef
import LTF.TOP3.ProgramRows

/-! T3-R. Simultaneous construction of the internal term row and
signed correctness for every source valuation at its exact depth. -/
namespace LTF.TOP3.Signs
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (Next)
open LTF.I.Translate.Internal
open LTF.SUPPLY.TranslatePositive (Input high_ne_low fresh_ne fresh_more)
open LTF.SUPPLY.Output (conjLeft_lt conjRight_lt)
variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e i j k p q t u v w x y z : M} {P Q : Prop}
open LTF.A.Model.Cutoff
open LTF.I.Translate (program)
open LTF.I.Translate.PAInd
open LTF.I.Translate.Source

theorem freshBound (h : Fresh d j z) : le d j := by
  obtain ⟨i,_,di,ij⟩ := h
  exact le_trans di (le_of_lt ij)

theorem nextFresh (h : le d j) : Fresh d (S j) (high j) :=
  ⟨j,rfl,h,lt_succ_self _⟩

theorem leftFresh (h : le d j) : Fresh d (S (S j)) (high j) :=
  fresh_more (nextFresh h)

theorem rightFresh (h : le d j) : Fresh d (S (S j)) (high (S j)) :=
  nextFresh (le_trans h (le_of_lt (lt_succ_self _)))

theorem termZero (d : M) : TermOK (node 1 (num 0) (num 0)) d := by
  intro j z hz
  refine ⟨_,Rows.zeroRow d j z,fun a _ => ⟨num 0,?_,zeroGraph hz⟩⟩
  exact leaf (x := num 0) fun _ => .inl ⟨rfl,rfl⟩

theorem termVariable (d i : M) (hi : lt i d) : TermOK (node 0 i (num 0)) d := by
  obtain ⟨l,h⟩ := lt_iff_add.mp hi
  have depth : d = add l (S i) := by rw [h,add_succ,add_succ,add_comm i l]
  clear h
  subst d
  intro j z _
  refine ⟨_,Rows.variableRow l i j z,?_⟩
  intro a da
  obtain ⟨v,entry⟩ := get_of_drop da hi
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,entry⟩)),variableGraph entry l z⟩

theorem TermOK.succ (child : TermOK x d) : TermOK (node 2 x (num 0)) d := by
  intro j z hz
  have h := freshBound hz
  obtain ⟨p,pr,hp⟩ := child _ _ (nextFresh h)
  refine ⟨_,Rows.succRow z pr,?_⟩
  intro a da
  obtain ⟨v,ev,g⟩ := hp a da
  refine ⟨S v,?_,successorGraph h hz g⟩
  exact joinSteps ev ev (fun _ l _ => .inr (.inr ⟨l,.inl ⟨rfl,rfl⟩⟩))

private theorem binaryTerm (tag : Nat) (g : B.ArithGraph.Ternary) (f : M → M → M)
    (kernel : Kernel g f)
    (row : ∀ {j z p q : M},
      Derived program (termRow x d (S (S j)) (high j) p) →
      Derived program (termRow y d (S (S j)) (high (S j)) q) →
      Derived program (termRow (node tag x y) d j z (opAt g j z p q)))
    (step : ∀ (a v w : M) (R : M → M → Prop), R x v → R y w →
      TStep R a (node tag x y) (f v w) x y v w)
    (l : TermOK x d) (r : TermOK y d) : TermOK (node tag x y) d := by
  intro j z hz
  have h := freshBound hz
  obtain ⟨p,pr,hp⟩ := l _ _ (leftFresh h)
  obtain ⟨q,qr,hq⟩ := r _ _ (rightFresh h)
  refine ⟨_,row (z := z) pr qr,?_⟩
  intro a da
  obtain ⟨v,ev,gv⟩ := hp a da
  obtain ⟨w,ew,gw⟩ := hq a da
  exact ⟨_,joinSteps ev ew (step a v w),operationGraph kernel h hz gv gw⟩

theorem TermOK.plus (K : Kernels M) (l : TermOK x d) (r : TermOK y d) :
    TermOK (node 3 x y) d :=
  binaryTerm 3 _ _ K.plus (fun {j z p q} => Rows.addRow z)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inl ⟨rfl,rfl⟩⟩⟩)) l r

theorem TermOK.times (K : Kernels M) (l : TermOK x d) (r : TermOK y d) :
    TermOK (node 4 x y) d :=
  binaryTerm 4 _ _ K.times (fun {j z p q} => Rows.mulRow z)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)) l r

theorem TermOK.power (K : Kernels M) (l : TermOK x d) (r : TermOK y d) :
    TermOK (node 5 x y) d :=
  binaryTerm 5 _ _ K.power (fun {j z p q} => Rows.powRow z)
    (fun _ _ _ _ h k => .inr (.inr ⟨h,.inr ⟨k,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)) l r

#print axioms termVariable
#print axioms TermOK.succ
#print axioms TermOK.power
end LTF.TOP3.Signs
