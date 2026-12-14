import LTF.TOP3.Earlier
import LTF.TOP3.OneTrial

/-! T3-R. Append the actual zeroth instance to a standard checked
tape. The conclusion of the longer proof is the original translated
formula. Its trial request is recomputed on the **longer** tape.
No assertion of the existence of this trial is made here. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B.Internal LTF.B.Internal.Replay
variable {M : Type} [Ops M] [IsPA M]

def args (b a d : M) := ext d (ext a (ext b Fin.elim0))

/-- Arithmetic and translation part of acceptance, with the proof
input removed and the requested translated output q fixed. -/
def Source (b a q : M) : Prop :=
  sat (ext a (ext b Fin.elim0)) (A.Outer.shape (.var 1) (.var 0)) ∧
  ∃ u, sat (ext u (ext a (ext b Fin.elim0)))
      (A.Outer.instanceGraph (.var 2) (.var 1) (.var 0)) ∧
    sat (ext u (ext q Fin.elim0)) I.fixedBackend.translate

private theorem readCheck (K : A.Outer.Backend) (b a d : M) :
    sat (args b a d) (A.Outer.checked K (.var 2) (.var 1) (.var 0)) ↔
    ∃ u q, sat (ext u (ext a (ext b Fin.elim0)))
      (A.Outer.instanceGraph (.var 2) (.var 1) (.var 0)) ∧
      sat (ext u (ext q Fin.elim0)) K.translate ∧
      sat (ext d (ext q Fin.elim0)) K.prfTE := by
  simp only [A.Outer.checked,sat_ex,sat_and,A.Outer.instanceGraph,
    I.Lines.ternary,I.Lines.binary,val_lift,val]
  <;> rfl

theorem accepted_iff (b a d : M) :
    sat (args b a d) I.datum.accepted ↔ ∃ q, Source b a q ∧ Checked d q := by
  change sat (args b a d) (A.Outer.accepted I.fixedBackend (.var 2) (.var 1) (.var 0)) ↔ _
  have same : sat (args b a d) (A.Outer.shape (.var 2) (.var 1)) ↔
      sat (ext a (ext b Fin.elim0)) (A.Outer.shape (.var 1) (.var 0)) := by
    rw [sat_shape,sat_shape] <;> rfl
  rw [A.Outer.accepted,sat_and,same,readCheck]
  constructor
  · rintro ⟨shape,u,q,inst,tr,ok⟩
    exact ⟨q,⟨shape,u,inst,tr⟩,ok⟩
  · rintro ⟨q,⟨shape,u,inst,tr⟩,ok⟩
    exact ⟨shape,u,q,inst,tr,ok⟩

theorem truth_iff (b a d : M) : sat (args b a d) I.datum.truth ↔
    ∃ z t m, b = pair t m ∧ Drops z t a ∧ Holds m z := by
  rw [F.Internal.Triple.truth,sat_ex]
  exact exists_congr (SUPPLY.Numeric.payloadAt _)

def ground (m : Nat) := B.instanceAt B.embedding m
def tail (m : Nat) := B.single (.scheme m) (ground m)

theorem tailChecks (m : Nat) : B.check B.TE (tail m) (ground m) = true :=
  B.single_correct (o := .scheme m) rfl

theorem tapeOk {p : B.Tape} {q : B.Fm} (hp : B.check B.TE p q = true) :
    Checked (num (B.tapeCode p) : M) (num q.code) := by
  have ok : B.Prf_TE (B.tapeCode p) q.code = true :=
    (B.Prf_code B.TE p q).trans hp
  exact (I.Lines.prf (M := M) Fin.elim0 (.num (B.tapeCode p)) (.num q.code)).mp
    (sound (B.prf_num ok) Fin.elim0)

theorem numeralSingle (m : Nat) (q : B.Fm) :
    (num (B.tapeCode (B.single (.scheme m) q)) : M) = single (num m) (num q.code) := by
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,B.node,
    B.encList,id_eq,numCons]
  <;> rfl

theorem tailOk (m : Nat) :
    Checked (single (num m : M) (num (ground m).code)) (num (ground m).code) := by
  rw [← numeralSingle]
  exact tapeOk (tailChecks m)

private theorem dropsAppend (p w : B.Tape) :
    Drops (num (B.tapeCode (p ++ w)) : M) (num p.length) (num (B.tapeCode w)) := by
  induction p with
  | nil => exact drops_start _
  | cons l p ih =>
    rw [List.cons_append,B.tapeCode,B.encList,numCons,List.length_cons,numeral p.length]
    exact drops_next _ ih

def padded (b a : M) (p : B.Tape) :=
  args b a (num (B.tapeCode (p ++ tail 0)))

theorem paddedRow (b a : M) (p : B.Tape) :
    Drops (padded b a p 0) (num p.length)
      (single (num 0) (num (ground 0).code)) := by
  rw [← numeralSingle]
  exact dropsAppend p (tail 0)

theorem paddedAccepted (b a : M) (p : B.Tape) (q : B.Fm)
    (src : Source b a (num q.code)) (hp : B.check B.TE p q = true) :
    sat (padded b a p) I.datum.accepted :=
  (accepted_iff ..).mpr ⟨num q.code,src,tapeOk
    (B.check_append hp (B.check_iff.mp (tailChecks 0)).1)⟩

/-- At a negative arithmetic input the exact batch on this tape
requires only its one trial. The checked, oldest row is unchanged. -/
theorem paddedHost (b a : M) (p : B.Tape) (q : B.Fm)
    (src : Source b a (num q.code)) (hp : B.check B.TE p q = true)
    (bad : ¬ sat (args b a (num (B.tapeCode p))) I.datum.truth) :
    Host (padded b a p) ↔ Test (padded b a p) := by
  constructor
  · intro h
    obtain ⟨r,hf⟩ := Host.failedAtCount _ h
    exact ⟨r,((sat_and ..).mp hf).1⟩
  · intro test
    apply hostOfTest _ (paddedAccepted b a p q src hp) test
    exact fun yes => bad ((truth_iff ..).mpr ((truth_iff ..).mp yes))

/-- A positive consequence with no ordinary-origin hypotheses:
any such failure forces a strictly smaller bad ordinary origin.
The conclusion is about this host, not a different proof. -/
theorem paddedObstruction (high : FixedHigh) (b a : M) (p : B.Tape) (q : B.Fm)
    (src : Source b a (num q.code)) (hp : B.check B.TE p q = true)
    (test : Test (padded b a p))
    (bad : ¬ sat (args b a (num (B.tapeCode p))) I.datum.truth) :
    Smaller (padded b a p 0) (single (num 0) (num (ground 0).code)) :=
  high_iff_smaller.mp high M _ ((paddedHost b a p q src hp bad).mpr test)
    _ _ _ _ (tailOk 0) (paddedRow b a p)

theorem finiteReflection (clean : CleanHosts) (b a : M) (p : B.Tape) (q : B.Fm)
    (src : Source b a (num q.code)) (hp : B.check B.TE p q = true)
    (test : Test (padded b a p)) :
    sat (args b a (num (B.tapeCode p))) I.datum.truth := by
  apply Classical.byContradiction
  intro bad
  exact clean M _ ((paddedHost b a p q src hp bad).mpr test)
    _ _ _ _ (tailOk 0) (paddedRow b a p)

#print axioms paddedRow
#print axioms paddedHost
#print axioms paddedObstruction
#print axioms finiteReflection
end LTF.TOP3.High
