import LTF.F.Internal

/-! Object-level inferences for coded items. None use soundness or
quantification over a Lean family of proofs indexed by numerals. -/

namespace LTF.F.Internal
open Laver.Arith

variable {n : Nat} {Γ : Context n}

/-- The second witness is the new innermost variable. -/
def fuse (a b : Form (n+1)) (c : Form n) : Form n :=
  .all (.all (.imp a.lift (.imp (skip b) c.lift.lift)))

theorem combine {a b : Form (n+1)} {c : Form n}
    (ha : Proof Γ (.ex a)) (hb : Proof Γ (.ex b)) (f : Proof Γ (fuse a b c)) :
    Proof Γ c := by
  have key : Proof Γ (.imp (.ex b) c) := by
    apply Proof.intro
    have rule := (f.more (.ex b)).fresh.fresh
    apply Proof.exE (ha.more _)
    have second : Proof (a :: raiseCtx (.ex b :: Γ)) (.ex (skip b)) :=
      (Proof.here (Form.ex b).lift (raiseCtx Γ)).more a
    apply Proof.exE second
    have x := (rule.more a.lift).mp (.here _ _)
    exact (x.more _).mp (.here _ _)
  exact key.mp hb

/-- A list position outside the requested length uses a trivial item.
item(w,i,...) certifies one item, cover(s,i,...) covers the first i.
The step has access to both old witnesses and may choose a new stage. -/
structure Batch (n : Nat) where
  item : Form (n+2)
  cover : Form (n+2)

namespace Batch
variable (B : Batch n)

def init : Form n := (Form.ex B.cover).inst (.num 0)
def merge : Form n :=
  .all (fuse B.item B.cover ((Form.ex B.cover).sub (succSub n)))
def each : Form n := .all (.ex B.item)

theorem allPrefixes (one : Proof Γ B.each) (zero : Proof Γ B.init)
    (nextStep : Proof Γ B.merge) : Proof Γ (.all (.ex B.cover)) := by
  refine collect (ok := .ex B.item) one zero ?_
  apply Proof.gen
  apply Proof.intro
  apply Proof.intro
  exact combine ((Proof.here (.ex B.item) _).more _) (.here _ _)
    ((nextStep.fresh.more _).more _)

theorem atLength (one : Proof Γ B.each) (zero : Proof Γ B.init)
    (nextStep : Proof Γ B.merge) (len : Term n) :
    Proof Γ ((Form.ex B.cover).inst len) :=
  (B.allPrefixes one zero nextStep).spec len

end Batch

/-- Nonexistence of an unbounded family of zero-input failures.
Slots (realization, length minus one, packed instance). -/
structure Window where
  admitsZero : Form 3
  hit : Form 3

namespace Window
variable (W : Window)

def failures : Form 1 := .all (.ex (.and W.admitsZero (.neg W.hit)))
def finite : Form 1 := .neg W.failures
def supply : Form 0 := .imp ltSentence (.all (.all (.ex W.admitsZero)))
def forgetBound (D : Reflection) : Form 0 :=
  .all (.imp D.shape (.all (.all (.imp W.hit D.truth.lift.lift))))

/-- Insert a negative test at the very realization provided by the trial
existence theorem. No choice of a witness or substitution lemma is needed. -/
theorem addNegative {trial hit : Form (n+1)} {truth : Form n}
    (ex : Proof Γ (.ex trial)) (no : Proof Γ (.neg truth))
    (erase : Proof Γ (.all (.imp hit truth.lift))) :
    Proof Γ (.ex (.and trial (.neg hit))) := by
  let r := Form.all (.neg (.and trial (.neg hit)))
  have blocked : Proof Γ (.imp (.neg truth) (.imp r (.all (.neg trial)))) := by
    apply Proof.intro
    apply Proof.intro
    have rule := ((erase.more (.neg truth)).more r).fresh
    have hn : Proof (raiseCtx (r :: .neg truth :: Γ)) (.neg truth.lift) :=
      (Proof.here (Form.neg truth).lift (raiseCtx Γ)).more _
    apply Proof.gen
    apply Proof.negI (q := .and trial (.neg hit))
    · refine Proof.pair (.here _ _) ?_
      apply Proof.negI (q := truth.lift)
      · exact ((rule.more _).more _).mp (.here _ _)
      · exact (hn.more _).more _
    · exact (Proof.fresh (p := .neg (.and trial (.neg hit))) (Proof.here r (.neg truth :: Γ))).more _
  exact .negI ((blocked.mp no).more r |>.mp (.here _ _)) (ex.more r)

theorem returns (D : Reflection) (trials : PA W.supply)
    (erase : PA (W.forgetBound D)) : PA (D.returns W.finite) := by
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  let a := Form.and D.shape W.finite
  have z : Proof [a, ltSentence.lift] (.all (.ex W.admitsZero)) :=
    ((trials.more ltSentence |>.mp (.here _ _)).fresh).more _
  have e : Proof [a, ltSentence.lift] (.all (.all (.imp W.hit D.truth.lift.lift))) :=
    erase.fresh.closed.mp (Proof.here a _).fst
  apply Proof.reductio (q := W.failures)
  · apply Proof.gen
    exact addNegative (truth := D.truth.lift)
      ((z.more _).fresh) (.here _ _) ((e.more _).fresh)
  · exact (Proof.here a _).snd.more _

/-- The only open slots while searching for the counterstructure are
the packed code and the eigenvariables introduced by the finite tasks. -/
def counter (D : Reflection) : Context 1 :=
  [W.failures, D.accepted, ltSentence.lift]

/-- Rules at a single common realization. The count i in cover(r,i,e)
is also used as the requested edge budget minus one. The trial can be
chosen this long because the final condition is live. At an adequate
count all numeral chains and names are present. -/
structure Reading where
  batch : Batch 1
  enough : Form 2
  numerals : Form 3
  bounds : Form 3
  matrix : Form 3

def whenFull (X : Reading) (t : Form 3) : Form 1 :=
  .all (.all (.imp X.enough.lift (.imp X.batch.cover t)))

/-- Each premise is an open PA sequent. In particular the numeral chain,
the component bounds and the matrix may not use different realizations. -/
structure Local (D : Reflection) (X : Reading) : Prop where
  length : Proof (W.counter D) (.ex X.enough)
  items : Proof (W.counter D) X.batch.each
  start : Proof (W.counter D) X.batch.init
  extend : Proof (W.counter D) X.batch.merge
  bad : Proof (W.counter D) (.all (.all (.imp X.batch.cover (.neg W.hit))))
  zeroSucc : Proof (W.counter D) (whenFull X X.numerals)
  small : Proof (W.counter D) (whenFull X X.bounds)
  atom : Proof (W.counter D) (whenFull X X.matrix)
  decode : Proof (W.counter D) (.all (.all (.imp X.numerals
    (.imp X.bounds (.imp X.matrix W.hit)))))

theorem verifies (D : Reflection) (X : Reading) (h : W.Local D X) :
    PA (D.verifies W.finite) := by
  let Γ := W.counter D
  have collected := X.batch.allPrefixes h.items h.start h.extend
  have none : Proof Γ (.all (.neg X.enough)) := by
    apply Proof.gen
    apply Proof.negI (q := .all (.neg X.batch.cover))
    · apply Proof.gen
      apply Proof.negI (q := W.hit)
      · have read (t : Form 3) (s : Proof Γ (whenFull X t)) :
            Proof (X.batch.cover :: X.enough.lift :: raiseCtx (raiseCtx Γ)) t :=
          ((((s.fresh.fresh).more X.enough.lift).mp (.here _ _)).more _).mp (.here _ _)
        have dec := (h.decode.fresh.fresh.more X.enough.lift).more X.batch.cover
        exact ((dec.mp (read _ h.zeroSucc)).mp (read _ h.small)).mp (read _ h.atom)
      · exact ((h.bad.fresh.fresh.more X.enough.lift).more X.batch.cover).mp (.here _ _)
    · exact collected.fresh.more _
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  exact Proof.negI none h.length

theorem lower (D : Reflection) (X : Reading) (h : W.Local D X)
    (trials : PA W.supply) (erase : PA (W.forgetBound D)) :
    PA (.imp ltSentence D.rfn) :=
  D.lower W.finite (W.verifies D X h) (W.returns D trials erase)

end Window

#check Batch.allPrefixes
#check Window.returns
#check Window.verifies
#check Window.lower
#print axioms Batch.allPrefixes
#print axioms Window.returns
#print axioms Window.verifies
#print axioms Window.lower

end LTF.F.Internal
