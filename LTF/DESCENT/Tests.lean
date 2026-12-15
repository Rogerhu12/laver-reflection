import LTF.DESCENT.Collect

/-! Each upper predicate needed for descent is read from one internal
formula at one slot of a coded environment. In the range test, the
element in the domain is bound at zero and the free output stays at
one. The input set occupies a slot beyond the span of the matrix. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF)
open LTF.B.Raw.ZACode (scheme sepA replA)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n z q : M}
open LTF.RULES.RawTree

def atSlot (p e i : M) (x : X) := w.holds p (w.put e i x)

def Represented (P : X → Prop) :=
  ∃ p e i : M, WF p ∧ ∀ x, w.atSlot p e i x ↔ P x

theorem memberTest (a : X) : w.Represented (fun x => w.mem x a) := by
  refine ⟨member (num 0) (num 1),w.put (num 0) (num 1) a,num 0,wfMemIntro _ _,?_⟩
  intro x
  rw [atSlot,w.memAt,w.here,w.other _ _ oneZero,w.here]

theorem twiceTest (a : X) : w.Represented (Adjacent.twoStep w a) := by
  let k := input (num 0 : M)
  refine ⟨someF (num 1) (conj (member (num 1) k) (member (num 0) (num 1))),
    w.put (num 0) k a,num 0,wfSome _ (wfConj (wfMemIntro _ _) (wfMemIntro _ _)),?_⟩
  intro x
  rw [atSlot,w.someAt,Adjacent.twoStep]
  apply exists_congr
  intro y
  rw [w.conjAt,w.memAt,w.memAt,w.here,w.other _ _ (inputOne _),
    w.other _ _ (inputZero _),w.here,w.other _ _ zeroOne,w.here]

theorem subsetsTest (a : X) : w.Represented (fun x => G.Sub w.mem x a) := by
  let k := input (num 0 : M)
  refine ⟨each (num 1) (arrow (member (num 1) (num 0)) (member (num 1) k)),
    w.put (num 0) k a,num 0,wfAllIntro _ (wfImpIntro (wfMemIntro _ _) (wfMemIntro _ _)),?_⟩
  intro x
  rw [atSlot,w.allAt]
  apply forall_congr'
  intro y
  rw [w.impAt,w.memAt,w.memAt,w.here,w.other _ _ zeroOne,w.here,
    w.other _ _ (inputOne _),w.other _ _ (inputZero _),w.here]

theorem imageTest (h : WF p) (e : M) (a : X) :
    w.Represented (G.ImageOf w.mem (w.binary p e) a) := by
  obtain ⟨n,b⟩ := RULES.RawRun.total B.Raw.span p
  refine ⟨someF (num 0) (conj (member (num 0) (input n)) p),w.put e (input n) a,num 1,
    wfSome _ (wfConj (wfMemIntro _ _) h),?_⟩
  intro x
  rw [atSlot,w.someAt,G.ImageOf]
  apply exists_congr
  intro y
  have away := (Same.refl w p e).high h b (inputBound n) a
  rw [w.conjAt,w.memAt,w.here,w.other _ _ (inputZero n),w.other _ _ (inputOne n),
    w.here,w.swap h oneZero,((away.both (num 0) y).both (num 1) x).truth h]
  rfl

theorem represent {P : X → Prop} (h : Adjacent.Request w P) : w.Represented P := by
  cases h with
  | twice a => exact w.twiceTest a
  | subsets a => exact w.subsetsTest a
  | unary p e h => exact ⟨p,e,num 0,h,fun _ => Iff.rfl⟩
  | range p e a h => exact w.imageTest h e a

end LTF.DESCENT.World
