import LTF.B.FromTape.VariableNatural
import LTF.B.FromTape.InductiveGuard
import LTF.B.FromTape.WalkNext
import LTF.B.FromTape.WalkProject

/-! A simultaneous naturalness clause for value comparison. For
successor, open the child above the context and both formulas, obtain
its guard, apply closure, and discharge that witness. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open LTF.B.FromTape.Syntax (Formed)
open Fresh (Shift openAt)
open Change (Result diff)
open Source (equal impS negS andS allS exS)
open Translate (high localZero nextAt)
open Translate.Graph (nextValue succZ)
open Natural (localized)
variable {M : Type} [Ops M] {C d z j y f p l t k i x a b r w : M}

def NaturalValue (d z y f p : M) :=
  Value d z y f p ∧ ∀ C s u, Run d f p C s u →
    ∀ t r w, lt C t → lt (num 7) t → lt (high y) t →
      Shift z t s r → Shift (high y) t u w → Under C r (localized t)

variable [IsPA M]

theorem NaturalValue.var (room : Paired.Room d z j y) (hl : lt l d) :
    NaturalValue d z y (equal z l) (equal (high l) (high y)) := by
  refine ⟨Value.var room hl,?_⟩
  intro C s u h t r w _ _ _ g _
  exact variableNatural room hl h g

theorem NaturalValue.zero (room : Paired.Room d z j y) :
    NaturalValue d z y (Translate.emptyAt z) (localZero (high y)) := by
  refine ⟨Value.zero room,?_⟩
  intro C s u h t r w _ ht _ g _
  obtain ⟨rfl,rfl⟩ := zeroImages room h
  have e : lt (S z) t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) g.view.1
  have m : Source.Change z t z t := .inl ⟨rfl,rfl⟩
  rw [zeroSource m (diff (lt_succ_self z)).symm _ g]
  have q := InductiveGuard.zero ht (diff e)
  have v := Syntax.imp q.1 q.2.1
  exact ⟨h.context,v,(Local.discharge h.context (.leaf v q.2.2)).closed⟩

theorem combineGuard (left : Under C a x) (right : Under x b y) :
    Under C (andS a b) y := by
  have wa := (children left.2.1).1
  have ⟨wb,wy⟩ := children right.2.1
  have wc := left.1
  have pairW := Syntax.conj wa wb
  have f := Implies.trans left (Implies.imp (Implies.refl wa) right)
  have z : Local [a,negS y,andS a b,C] (impS a (impS b y)) :=
    .mp (.leaf (Syntax.imp wc f.2.1) f.2.2) (.weak _ (.weak _ (.weak _ (.hyp wc))))
  have n : Local [negS y,andS a b,C] (impS a (negS b)) :=
    Local.discharge wa (.mp (Local.turn wb wy (.mp z (.hyp wa))) (.weak _ (.hyp (Syntax.neg wy))))
  have m : Local [andS a b,C] y := Local.indirect wy n (.weak _ (.hyp pairW))
  exact ⟨wc,Syntax.imp pairW wy,(Local.discharge wc (Local.discharge pairW m)).closed⟩

/-- Elimination with an arbitrary internal eigenvariable, keeping the
context C unchanged. The two universal closures are formed in the
target calculus and contrapositive gives the existential rule. -/
theorem eliminateOpened (h : Under C r b) (g : Shift x k (negS a) (negS r))
    (ne : x ≠ k) (ck : lt C k) (bk : lt (negS b) k) : Under C (exS x a) b := by
  have wb := (children h.2.1).2
  have lift := h.turn.bind (Absence.high h.1 ck) (Absence.high (Syntax.neg wb) bk)
  have back := (g.backward.specialize g.view.2.2.1 g.view.2.1).bindAfter (g.free ne)
  have p := lift.trim (Implies.refl (Syntax.neg wb)) back
  exact p.turn.trim (Implies.refl (Syntax.neg back.2.1)) (Implies.dne wb)

private theorem larger (a b c d e f g : M) :
    ∃ k, lt a k ∧ lt b k ∧ lt c k ∧ lt d k ∧ lt e k ∧ lt f k ∧ lt g k := by
  let k := pair (pair (pair a b) (pair c d)) (pair (pair e f) g)
  have h₁ : lt (pair (pair a b) (pair c d)) k := fst_lt_pair _ _
  have h₂ : lt (pair (pair e f) g) k := snd_lt_pair _ _
  have hab := lt_trans (fst_lt_pair _ _) h₁
  have hcd := lt_trans (snd_lt_pair _ _) h₁
  have hef := lt_trans (fst_lt_pair _ _) h₂
  exact ⟨k,lt_trans (fst_lt_pair _ _) hab,lt_trans (snd_lt_pair _ _) hab,
    lt_trans (fst_lt_pair _ _) hcd,lt_trans (snd_lt_pair _ _) hcd,
    lt_trans (fst_lt_pair _ _) hef,lt_trans (snd_lt_pair _ _) hef,lt_trans (snd_lt_pair _ _) h₂⟩

private theorem negBelow (h : lt (negS a) t) : lt a t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h

private theorem rightBelow {i : Nat} (h : lt (H.pack i [a,b]) t) : lt b t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) h

private theorem bound (h : lt (nextValue z a) t) : lt (S (S z)) t := by
  have f : lt (andS a (succZ (S z) z (S (S z)))) t :=
    negBelow (rightBelow (i := 4) (negBelow h))
  have g : lt (succZ (S z) z (S (S z))) t :=
    negBelow (rightBelow (i := 3) (negBelow f))
  exact lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) g

private theorem actualStep (e : i ≠ x) (s : Source.Change x k a r) (u : Source.Change x k b w) :
    Result x k (succZ a b i) (succZ r w i) := by
  have h : Source.Change x k i i := .inr ⟨e,rfl⟩
  exact Result.all e ((Result.mem h u).equiv ((Result.mem h s).disj (Result.eqF h s)))

private theorem openResult (stable : Result z t a a) (g : Shift z t (nextValue z a) r) :
    r = exS (S z) (andS a (succZ (S z) t (S (S z)))) := by
  have e := (diff (lt_succ_self z)).symm
  have s : Source.Change z t (S z) (S z) := .inr ⟨e,rfl⟩
  have u : Source.Change z t z t := .inl ⟨rfl,rfl⟩
  have n := (diff (lt_trans (lt_succ_self z) (lt_succ_self _))).symm
  exact Result.ex e (stable.conj (actualStep n s u)) _ g

theorem NaturalValue.succ (room : Paired.Room d z j y) (prev : NaturalValue d (S z) j f p) :
    NaturalValue d z y (nextValue z f) (nextAt j (high y) p) := by
  refine ⟨Value.succ room prev.1,?_⟩
  intro C s u history t r w _ ht _ g _
  obtain ⟨a,b,rfl,rfl,child⟩ := history.next room
  have stab := (prev.1.2.2.2.2 C a b child).1 z t room.1 (lt_succ_self z)
  have rt := bound g.view.1
  have eq := openResult stab g
  subst r
  have wa : Formed (andS a (succZ (S z) t (S (S z)))) :=
    Bottom.inner (Bottom.body (Bottom.inner g.view.2.2.1))
  have wb := (child.forms prev.1.1 prev.1.2.1).2
  obtain ⟨k,ck,lo,jk,tk,bk,nk,ak⟩ := larger C (num 7) (high j) t b
    (negS (localized t)) (negS (andS a (succZ (S z) t (S (S z)))))
  obtain ⟨_,opened⟩ := openAt (S z) (Syntax.neg wa) ak
  obtain ⟨_,rfl,body⟩ := Change.pullNeg opened
  obtain ⟨u,v,rfl,inner,step⟩ := Change.pullConj body
  have xk := lt_trans (lt_succ_self (S z)) (lt_trans rt tk)
  have m : Source.Change (S z) k (S z) k := .inl ⟨rfl,rfl⟩
  have n : Source.Change (S z) k t t := .inr ⟨(diff (lt_trans (lt_succ_self (S z)) rt)).symm,rfl⟩
  have e := actualStep (diff (lt_succ_self (S z))).symm m n v step
  subst v
  obtain ⟨q,other⟩ := openAt (high j) wb bk
  have current := prev.2 C a b child k u q ck lo jk inner other
  have nextGuard := InductiveGuard.successor lo ht (diff (lt_trans rt tk)) (diff rt)
  exact eliminateOpened (combineGuard current nextGuard) opened (diff xk) ck nk

#check NaturalValue.var
#print axioms NaturalValue.var
#check NaturalValue.zero
#print axioms NaturalValue.zero
#check NaturalValue.succ
#print axioms NaturalValue.succ
end LTF.B.FromTape.Witness.Walk
