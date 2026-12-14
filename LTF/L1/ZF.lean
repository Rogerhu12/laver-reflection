import LTF.B.Classify

/-! Open the current conclusion before inspecting the certificate.
An internal matrix stays a variable of PA throughout the two scheme cases. -/
namespace LTF.L1.ZFStep
open Laver.Arith
open LTF.A.Model
open LTF.I.Lines (Reading suffix)
open LTF.B.Raw.ZACode
open LTF.B.HeadCheck
open LTF.F.Internal (skip)
open LTF.B
open LTF.B.Internal
open LTF.B.Internal.Replay

def prior (r : Reading) : Context 8 :=
  raiseCtx (suffix :: (I.Lines.table r.truth).zf :: r.context)

def frame (r : Reading) : Context 8 :=
  B.prfAt (.var 1) (.var 0) :: prior r

def directLane : Form 8 :=
  (B.Raw.verify B.embedding).graph (pairT (.var 1) (.var 0)) (.num 1)

def fixedLane : Form 8 := accepts fixedRules (.var 1) (.var 0)
def spliceLane : Form 8 := splice fixedRules (.var 1) (.var 0)

/-- z,c,t,zList,trial,i,d,a,b. The trace compares the actual c with
the regenerated conclusion and the actual z with its origin code. -/
def src : Form 9 :=
  .ex (.eq (.var 3) (pairT (nodeT 0 [.var 2,nodeT 0 [nodeT 7 [.var 1]]]) (.var 0)))

def test (a : B.Raw.A) : Form 9 :=
  a.graph (pairT (.var 0) (.var 1)) (.num 1)

def checked : Form 8 := .ex (.and src (test B.Raw.zf))

def CaseOf (r : Reading) (a : B.Raw.A) : Prop :=
  Proof (test a :: src :: raiseCtx (frame r)) (skip r.truth).lift

private theorem joinTrace {n : Nat} {Γ : Context n} {p a b : Form n}
    (l : Proof (a :: Γ) p) (r : Proof (b :: Γ) p) :
    Proof (B.Raw.unionF a b :: Γ) p := by
  apply I.consequence
  intro M _ _ ρ h
  have rest : SatCtx ρ Γ := fun _ hi => h _ (.tail _ hi)
  rcases (satUnion ρ a b).mp (h _ (.head _)) with ha|hb
  · exact soundCtx l ρ (rest.cons ha)
  · exact soundCtx r ρ (rest.cons hb)

private theorem openBlock {M : Type} [Ops M] {n : Nat}
    (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : sat ρ (B.Internal.bind true n k p)) :
    ∃ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) ∧ sat η p := by
  induction k with
  | zero => exact ⟨ρ,fun _ => rfl,h⟩
  | succ k ih =>
    obtain ⟨η,he,hx⟩ := ih (.ex p) h
    obtain ⟨x,hp⟩ := (sat_ex ..).mp hx
    refine ⟨ext x η,?_,hp⟩
    intro t
    rw [upN,val_lift,he]

private theorem notMP {M : Type} [Ops M] [IsPA M] {n : Nat} (η : Fin n → M)
    (p v : RecT n) (a b : Term n) (q o l : M)
    (e : row q (one 0 o) l = val η (mpT p v a b).tape) : False := by
  change row q (one 0 o) l = row (val η b) (three 1 (val η v.len) (num 0) (val η a))
    (add (val η v.tape) (mul (val η v.span) (val η p.tape))) at e
  have rule := (pair_inj (pair_inj (pair_inj (pair_inj e).1).2).2).1
  exact oneNe (pair_inj rule).1.symm

private theorem notBlock {M : Type} [Ops M] [IsPA M] {n : Nat}
    (η : Fin n → M) (cs : List Clause) (d c : Term n) (w : Vec 14 n)
    (q o l : M) (e : val η d = row q (one 0 o) l)
    (h : sat η (Splice.block cs d c w)) : False := by
  unfold Splice.block Splice.body at h
  have eq := ((sat_and ..).mp ((sat_and ..).mp ((sat_and ..).mp h).2).2).2
  rw [sat,Splice.result] at eq
  exact notMP η _ _ _ _ q o l (e.symm.trans eq)

theorem noSplice {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) (q o l : M)
    (e : ρ 1 = row q (one 0 o) l) (lane : sat ρ spliceLane) : False := by
  unfold spliceLane splice at lane
  obtain ⟨η,up,block⟩ := openBlock ρ 14 _ lane
  exact notBlock η fixedRules (upN 14 (.var 1 : Term 8)) (upN 14 (.var 0 : Term 8))
    (slots 8 14) q o l ((up (.var 1)).trans e) block

/-- The final MP annotation of a splice is incompatible with a ZF row. -/
theorem exclude (r : Reading) : Proof (prior r) (.neg spliceLane) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have h : sat ρ (I.Lines.table r.truth).zf.lift := ctx _ (.tail _ (.head _))
  change sat ρ (Form.and I.Lines.active (I.Instruction.zf (.var 0))).lift at h
  rw [Form.lift,sat_sub,sat_and] at h
  have z := h.2
  simp only [I.Instruction.zf,I.Instruction.starts,sat_ex,sat] at z
  obtain ⟨o,q,l,e⟩ := z
  change ρ 1 = row q (one 0 (one 7 o)) l at e
  exact noSplice ρ q (one 7 o) l e

theorem trace (r : Reading) (scan : Proof (directLane :: prior r) checked)
    (horn : Proof (fixedLane :: prior r) checked) : Proof (frame r) checked := by
  have other : Proof (spliceLane :: prior r) checked :=
    .reductio (q := spliceLane) ((Proof.here _ _).more _) (((exclude r).more _).more _)
  exact joinTrace scan (joinTrace horn other)

private theorem joinCase {r : Reading} {a b : B.Raw.A}
    (left : CaseOf r a) (right : CaseOf r b) : CaseOf r (eitherA a b) := by
  unfold CaseOf
  apply I.consequence
  intro M _ _ ρ h
  have rest : SatCtx ρ (src :: raiseCtx (frame r)) := fun _ hi => h _ (.tail _ hi)
  have e : sat ρ (test (eitherA a b)) := h _ (.head _)
  rw [test, satGraph] at e
  rcases runEither (a := a) (b := b) e with ha|hb
  · exact soundCtx left ρ (rest.cons ((satGraph ..).mpr ha))
  · exact soundCtx right ρ (rest.cons ((satGraph ..).mpr hb))

def literal (z : B.ZAx) : Form 9 :=
  .and (.eq (.var 0) (.num z.code)) (.eq (.var 1) (.num z.form.code))

def LiteralCase (r : Reading) (z : B.ZAx) : Prop :=
  Proof (literal z :: src :: raiseCtx (frame r)) (skip r.truth).lift

theorem fromLiteral {r : Reading} {z : B.ZAx} (h : LiteralCase r z) :
    CaseOf r (fixed z) := by
  unfold CaseOf
  apply I.consequence
  intro M _ _ ρ ctx
  have rest : SatCtx ρ (src :: raiseCtx (frame r)) := fun _ hi => ctx _ (.tail _ hi)
  have e : sat ρ (test (fixed z)) := ctx _ (.head _)
  rw [test,satGraph,valPair] at e
  obtain ⟨v,hv,he⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons z.code z.form.code)) e
  have eq := (runId hv).symm.trans (runLit he)
  rw [numCons] at eq
  have source : sat ρ (literal z) := by
    rw [literal,sat_and]
    exact pair_inj eq
  exact soundCtx h ρ (rest.cons source)

private theorem getMatrix {M : Type} [Ops M] [IsPA M] {k : Nat} {p c v : M}
    (h : Runs B.Raw.ZACode.matrix (pair (one k p) c) v) : v = p :=
  hdOf (a := B.Raw.A.id.hd.tl) (q := num 0)
    (fun _ hh => tlOf (a := B.Raw.A.id.hd) (p := num k) (fun _ h' => fstOf h') hh) h

private theorem splitScheme {M : Type} [Ops M] [IsPA M] (k : Nat) (body : B.Raw.A)
    {o c : M} (h : Runs (scheme k body) (pair o c) (num 1)) :
    ∃ p u, o = one k p ∧ Runs B.Raw.wf p (num 1) ∧ Runs body p u ∧ Runs closeA u c := by
  let srcA := B.Raw.A.tag k [B.Raw.ZACode.matrix]
  let res := closeA.comp (body.comp B.Raw.ZACode.matrix)
  have chk := runBoth (a := B.Raw.wf.comp B.Raw.ZACode.matrix)
    (b := B.Raw.TapeAux.eqT B.Raw.A.id (srcA.pair res)) h
  obtain ⟨w,hw,he⟩ := runEq chk.2
  rw [runId hw] at he
  obtain ⟨o',c',ho,hc,hh⟩ := runPair he
  obtain ⟨i,v,hk,hl,ei⟩ := runPair ho
  obtain ⟨p,z,_,hz,ep⟩ := runPair hl
  have hx : o' = one k p := by rw [ei,runLit hk,ep,runLit hz] <;> rfl
  have eo := (pair_inj hh).1.trans hx
  have ec := (pair_inj hh).2
  obtain ⟨f,hf,hform⟩ := runComp chk.1
  obtain ⟨u,hu,hclose⟩ := runComp hc
  obtain ⟨g,hg,hbody⟩ := runComp hu
  rw [eo] at hf hg
  rw [getMatrix hf] at hform
  rw [getMatrix hg] at hbody
  rw [← ec] at hclose
  exact ⟨p,u,eo,hform,hbody,hclose⟩

/-- u,p,z,c,t,... after two existential introductions. -/
def expanded (k : Nat) (body : B.Raw.A) : Form 11 :=
  .and (.eq (.var 2) (nodeT k [.var 1]))
    (.and (B.Raw.wf.graph (.var 1) (.num 1))
      (.and (body.graph (.var 1) (.var 0)) (closeA.graph (.var 0) (.var 3))))

def codedBody (k : Nat) (body : B.Raw.A) : Form 9 := .ex (.ex (expanded k body))

def BodyCase (r : Reading) (k : Nat) (body : B.Raw.A) : Prop :=
  Proof (codedBody k body :: src :: raiseCtx (frame r)) (skip r.truth).lift

theorem fromBody {r : Reading} {k : Nat} {body : B.Raw.A} (s : BodyCase r k body) :
    CaseOf r (scheme k body) := by
  unfold CaseOf
  apply I.consequence
  intro M _ _ ρ h
  have e : sat ρ (test (scheme k body)) := h _ (.head _)
  rw [test,satGraph,valPair] at e
  obtain ⟨p,u,ho,hw,hb,hc⟩ := splitScheme k body e
  have rest : SatCtx ρ (src :: raiseCtx (frame r)) := fun _ hi => h _ (.tail _ hi)
  apply soundCtx s ρ
  apply rest.cons
  simp only [codedBody,expanded,sat_ex,sat_and,satGraph,sat]
  exact ⟨p,u,ho,hw,hb,hc⟩

def opened (r : Reading) (k : Nat) (body : B.Raw.A) : Context 11 :=
  expanded k body :: raiseCtx (raiseCtx (src :: raiseCtx (frame r)))

/-- Test the unclosed body in slot zero, retaining the six local slots
and skipping p, the origin z, the closed code c and the suffix t. -/
def beforeClose (r : Reading) : Form 11 := skip (skip (skip (skip r.truth)))

def Closure (r : Reading) (k : Nat) (body : B.Raw.A) : Prop :=
  Proof (opened r k body)
    (.imp (beforeClose r) (skip r.truth).lift.lift.lift)

theorem closeCase {r : Reading} {k : Nat} {body : B.Raw.A}
    (valid : Proof (opened r k body) (beforeClose r)) (cl : Closure r k body) :
    BodyCase r k body := by
  have closed : Proof (opened r k body) (skip r.truth).lift.lift.lift :=
    Proof.mp cl valid
  unfold BodyCase
  apply I.consequence
  intro M _ _ ρ h
  have rest : SatCtx ρ (src :: raiseCtx (frame r)) := fun _ hi => h _ (.tail _ hi)
  have code : sat ρ (codedBody k body) := h _ (.head _)
  rw [codedBody,sat_ex] at code
  obtain ⟨p,hp⟩ := code
  obtain ⟨u,hu⟩ := (sat_ex ..).mp hp
  have ctx : SatCtx (ext u (ext p ρ)) (opened r k body) :=
    ((raise_iff u).mpr ((raise_iff p).mpr rest)).cons hu
  have out := soundCtx closed _ ctx
  rw [sat_lift,sat_lift] at out
  exact out

structure Leaves (r : Reading) : Prop where
  scan : Proof (directLane :: prior r) checked
  horn : Proof (fixedLane :: prior r) checked
  extensional : LiteralCase r .ext
  emptySet : LiteralCase r .empty
  pairing : LiteralCase r .pair
  unionSet : LiteralCase r .union
  powers : LiteralCase r .power
  infinity : LiteralCase r .infinity
  foundation : LiteralCase r .foundation
  separation : Proof (opened r 7 sepA) (beforeClose r)
  closeSep : Closure r 7 sepA
  replacement : Proof (opened r 8 replA) (beforeClose r)
  closeRepl : Closure r 8 replA

theorem zf (r : Reading) (h : Leaves r) : r.ZF := by
  have allCases : CaseOf r B.Raw.zf :=
    joinCase (fromLiteral h.extensional) (joinCase (fromLiteral h.emptySet)
      (joinCase (fromLiteral h.pairing) (joinCase (fromLiteral h.unionSet)
        (joinCase (fromLiteral h.powers) (joinCase (fromLiteral h.infinity)
          (joinCase (fromLiteral h.foundation)
            (joinCase (fromBody (closeCase h.separation h.closeSep))
              (fromBody (closeCase h.replacement h.closeRepl)))))))))
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE (trace r h.scan h.horn)
  have inp := Proof.here (.and src (test B.Raw.zf)) (raiseCtx (frame r))
  exact (((Proof.intro (Proof.intro allCases)).more _).mp inp.fst).mp inp.snd

end LTF.L1.ZFStep
