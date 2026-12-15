import LTF.RULES.Tag6Padded
import LTF.A.InstanceTotal
import LTF.A.SubSupport

/-! The padded bad replacement row occurs in a genuinely accepted
ordinary translation tape.  Acceptance is proved in arbitrary PA
models; no final failing trial is postulated. -/
namespace LTF.RULES.Tag6Accepted
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.B.Internal
open LTF.I.References (Proved satProved)
open LTF.I
variable {M : Type} [Ops M] [IsPA M]

def source : A.Block 0 := ⟨0,.imp .bot (.imp .bot .bot)⟩

private def mat (a d p : M) :=
  pair (num 4) (pair a (pair d (pair p (num 0))))
private def block (k a d p : M) :=
  pair (num 5) (pair k (pair a (pair d (pair p (num 0)))))
private def output (a p : M) :=
  pair (num 6) (pair a (pair p (num 0)))
private def bot : M := node 10 (num 0) (num 0)
private def targetBot : M :=
  Choice.negCode (Diagonal.atom 4 (num 0) (Diagonal.atom 0 (num 0) (num 0)))

private theorem fire {cs : List Clause} {c : Clause} (member : c ∈ cs)
    (γ : Fin c.arity → M) (left : Proved cs (val γ c.lhs))
    (right : Proved cs (val γ c.rhs)) : Proved cs (val γ c.head) := by
  have proof : Proof [Horn.prov cs (c.lhs.sub (ids c.arity)),
      Horn.prov cs (c.rhs.sub (ids c.arity))]
      (Horn.prov cs (c.head.sub (ids c.arity))) :=
    Horn.fire member (ids c.arity) (.here _ _) (.hyp (.tail _ (.head _)))
  have runFire := sound (Proof.intro (Proof.intro proof)) γ
  simp only [sat,satProved,val_sub,ids,val] at runFire
  exact runFire right left

private theorem zero : Proved Translate.program (num 0 : M) :=
  (satProved Fin.elim0 Translate.program (.num 0)).mp
    (sound (Horn.zero Translate.program) Fin.elim0)

private def bottomClause : Clause :=
  Program.fact (Translate.matrix (Translate.src 10 (.num 0) (.num 0)) (.var 2)
    (Program.negF (Program.allF (.num 0) (Program.eqF (.num 0) (.num 0)))))

private def implicationClause : Clause :=
  Program.two (Translate.matrix (.var 0) (.var 2) (.var 3))
    (Translate.matrix (.var 1) (.var 2) (.var 4))
    (Translate.matrix (Translate.src 8 (.var 0) (.var 1)) (.var 2)
      (Program.impF (.var 3) (.var 4)))

private def blockClause : Clause :=
  Program.one (Translate.matrix (.var 0) (.var 2) (.var 3))
    (Translate.block (.num 0) (.var 0) (.var 2) (.var 3))

private def outputClause : Clause :=
  Program.one (Translate.block (.var 5) (.var 0) (.num 0) (.var 3))
    (nodeT 6 [B.Internal.pairT (.var 5) (.var 0),.var 3])

private theorem bottomMember : bottomClause ∈ Translate.program := by
  apply List.mem_append.mpr
  right
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private theorem implicationMember : implicationClause ∈ Translate.program := by
  apply List.mem_append.mpr
  right
  exact .tail _ (.tail _ (.head _))

private theorem blockMember : blockClause ∈ Translate.program := by
  apply List.mem_append.mpr
  right
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

private theorem outputMember : outputClause ∈ Translate.program := by
  apply List.mem_append.mpr
  right
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))

private theorem matrixBottom (d : M) :
    Proved Translate.program (mat bot d targetBot) := by
  exact fire bottomMember (fun _ => d) zero zero

private theorem matrixImp {a b d p q : M}
    (left : Proved Translate.program (mat a d p))
    (right : Proved Translate.program (mat b d q)) :
    Proved Translate.program (mat (node 8 a b) d (Diagonal.atom 3 p q)) := by
  let γ : Fin 10 → M :=
    ext a (ext b (ext d (ext p (ext q (fun _ : Fin 5 => num 0)))))
  exact fire implicationMember γ left right

private theorem blockZero {a d p : M}
    (body : Proved Translate.program (mat a d p)) :
    Proved Translate.program (block (num 0) a d p) := by
  let γ : Fin 10 → M :=
    ext a (ext (num 0) (ext d (ext p (fun _ : Fin 6 => num 0))))
  exact fire blockMember γ body zero

private theorem finish {k a p : M}
    (body : Proved Translate.program (block k a (num 0) p)) :
    Proved Translate.program (output (pair k a) p) := by
  let γ : Fin 10 → M := fun i =>
    match i.val with
    | 0 => a
    | 3 => p
    | 5 => k
    | _ => num 0
  exact fire outputMember γ body zero

private theorem blockCode {n : Nat} (p : A.Block n) :
    (num p.code : M) = pair (num p.arity) (num p.body.code) := by
  exact num_pair p.arity p.body.code

private theorem botCode {n : Nat} :
    (num (A.Bd.bot : A.Bd n).code : M) = bot := by
  rw [A.Bd.code,num_pair,num_pair]
  rfl

private theorem implicationCode {n : Nat} (a b : A.Bd n) :
    (num (A.Bd.imp a b).code : M) = node 8 (num a.code) (num b.code) := by
  rw [A.Bd.code,num_pair,num_pair]
  rfl

private theorem matrixCode :
    (num source.body.code : M) = node 8 bot (node 8 bot bot) := by
  change num (A.Bd.imp (.bot : A.Bd 0) (.imp .bot .bot)).code = _
  rw [implicationCode,implicationCode,botCode]

private theorem equalityCode (i j : Nat) :
    (num (B.Fm.eq i j).code : M) = Diagonal.atom 0 (num i) (num j) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  <;> rfl

private theorem universalCode (i : Nat) (a : B.Fm) :
    (num (B.Fm.all i a).code : M) = Diagonal.atom 4 (num i) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  <;> rfl

private theorem negativeCode (a : B.Fm) :
    (num (B.Fm.neg a).code : M) = Choice.negCode (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  <;> rfl

private theorem arrowCode (a b : B.Fm) :
    (num (B.Fm.imp a b).code : M) = Diagonal.atom 3 (num a.code) (num b.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  <;> rfl

private theorem bottomCode :
    (num Tag6Padded.bottom.code : M) = targetBot := by
  change num (B.Fm.neg (.all 0 (.eq 0 0))).code = _
  rw [negativeCode,universalCode,equalityCode]
  rfl

private theorem tautologyCode :
    (num Tag6Padded.tautology.code : M) =
      Diagonal.atom 3 targetBot (Diagonal.atom 3 targetBot targetBot) := by
  change num (B.Fm.imp Tag6Padded.bottom
    (.imp Tag6Padded.bottom Tag6Padded.bottom)).code = _
  rw [arrowCode,arrowCode,bottomCode]

private theorem derivation :
    Proved Translate.program
      (output (num source.code) (num Tag6Padded.tautology.code) : M) := by
  rw [blockCode,matrixCode,tautologyCode]
  exact finish (blockZero (matrixImp (matrixBottom (num 0))
    (matrixImp (matrixBottom (num 0)) (matrixBottom (num 0)))))

private theorem ordinary {n : Nat} (ρ : Fin n → M) :
    sat ρ (A.Outer.bin Translate.ordinary
      (.num source.code) (.num Tag6Padded.tautology.code)) := by
  rw [A.Outer.bin,sat_sub,Translate.ordinary,Program.atom,satProved]
  exact derivation

private theorem unrecognized {n : Nat} (ρ : Fin n → M) :
    ¬ sat ρ (I.Translation.recognized (.num source.code)) := by
  intro recognized
  obtain ⟨k,inst⟩ := (sat_ex ..).mp recognized
  obtain ⟨_,_,_,d,x,y,left,right,_⟩ :=
    (sat_instanceGraph (ext k ρ) A.Outer.fixed
      (A.Outer.single (.var 0)) (.num source.code)).mp inst
  change (num A.sigmaBlock.code : M) = pair d x at left
  change (num source.code : M) = pair d y at right
  rw [blockCode] at left right
  have two : (num 2 : M) = d := (pair_inj left).1
  have nil : (num 0 : M) = d := (pair_inj right).1
  exact (by decide : (2 : Nat) ≠ 0) (num_inj.mp (two.trans nil.symm))

private theorem translate {n : Nat} (ρ : Fin n → M) :
    sat ρ (A.Outer.bin I.fixedBackend.translate
      (.num source.code) (.num Tag6Padded.tautology.code)) := by
  change sat ρ (A.Outer.bin (I.translation Translate.ordinary)
    (.num source.code) (.num Tag6Padded.tautology.code))
  rw [A.Outer.bin,I.translation,I.Translation.sub_select]
  change sat ρ (I.Translation.select Translate.ordinary
    (.num source.code) (.num Tag6Padded.tautology.code))
  rw [I.Translation.select,sat,sat_and]
  intro _
  exact ⟨unrecognized ρ,ordinary ρ⟩

private theorem botCert (a d : M) : Inst.Cert a (num 2) bot d bot :=
  Inst.emit (Inst.leaf a) (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩))

private theorem impCert {a d x y : M}
    (left : Inst.Cert a (num 2) x d x)
    (right : Inst.Cert a (num 2) y d y) :
    Inst.Cert a (num 2) (node 8 x y) d (node 8 x y) := by
  refine Inst.emitTwo (k := 8) (j := 0) (r := 2) left
    (by rw [add_zero]; exact right) ?_
  exact fun _ z => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl z)))⟩)

private theorem instantiated {n : Nat} (ρ : Fin n → M) :
    sat ρ (A.Outer.instanceGraph (.num source.code) (.num 0) (.num source.code)) := by
  apply (sat_instanceGraph ρ _ _ _).mpr
  refine ⟨num 0,drops_start _,formed_num 0 source,
    num 0,num source.body.code,num source.body.code,blockCode source,blockCode source,?_⟩
  rw [matrixCode]
  exact impCert (botCert _ _) (impCert (botCert _ _) (botCert _ _))

/-- Resolve the two input slots while the formula and numerical codes remain
abstract. In particular no generated translation program is unfolded here. -/
private theorem binaryNumerals (p : Form 2) (b q : Nat)
    (h : sat (Fin.elim0 : Fin 0 → M) (A.Outer.bin p (.num b) (.num q))) :
    sat (ext (num b) (ext (num q) (Fin.elim0 : Fin 0 → M))) p :=
  (I.Lines.binary (Fin.elim0 : Fin 0 → M) p (.num b) (.num q)).mp h

/-- The ordinary source facts are independent of the padded proof tape.
They can therefore be paired with any checked tape having the same output. -/
theorem sourceData :
    sat (ext (num 0) (ext (num source.code) (Fin.elim0 : Fin 0 → M)))
      (A.Outer.shape (.var 1) (.var 0)) ∧
    sat (ext (num source.code) (ext (num 0) (ext (num source.code) (Fin.elim0 : Fin 0 → M))))
      (A.Outer.instanceGraph (.var 2) (.var 1) (.var 0)) ∧
    sat (ext (num source.code) (ext (num Tag6Padded.tautology.code) (Fin.elim0 : Fin 0 → M)))
      I.fixedBackend.translate := by
  refine ⟨?_,?_,?_⟩
  · exact (sat_shape _ _ _).mpr
      ⟨num 0,drops_start _,formed_num 0 source⟩
  · apply (sat_instanceGraph _ _ _ _).mpr
    exact (sat_instanceGraph Fin.elim0 _ _ _).mp (instantiated Fin.elim0)
  · exact binaryNumerals I.fixedBackend.translate source.code Tag6Padded.tautology.code
      (translate (Fin.elim0 : Fin 0 → M))

/-- Perform the backend conversion while the five terms are variables.
Specialization does not unfold the enormous checked tape numeral. -/
private theorem acceptFrom {n : Nat} {Γ : Context n}
    (b a d u q : Term n)
    (shape : Proof Γ (A.Outer.shape b a))
    (inst : Proof Γ (A.Outer.instanceGraph b a u))
    (translation : Proof Γ (A.Outer.bin I.fixedBackend.translate u q))
    (verified : Proof Γ (B.prfAt d q)) :
    Proof Γ (A.Outer.accepted I.fixedBackend b a d) := by
  have checked : Proof Γ (A.Outer.bin I.fixedBackend.prfTE d q) := by
    rw [A.Outer.bin,show I.fixedBackend.prfTE = B.prfTE from rfl,B.prfTE_sub]
    exact verified
  exact .pair shape
    (I.Upper.check I.fixedBackend b a d u q inst translation checked)

theorem accepted :
    PA (A.Outer.accepted I.fixedBackend (.num source.code) (.num 0)
      (.num (B.tapeCode Tag6Padded.tape))) := by
  have shape : PA (A.Outer.shape (.num source.code) (.num 0)) := by
    apply I.consequence
    intro N ops pa ρ _
    exact (sat_shape ρ _ _).mpr ⟨num 0,drops_start _,formed_num 0 source⟩
  have inst : PA (A.Outer.instanceGraph
      (.num source.code) (.num 0) (.num source.code)) := by
    apply I.consequence
    intro N ops pa ρ _
    exact instantiated ρ
  have translation : PA (A.Outer.bin I.fixedBackend.translate
      (.num source.code) (.num Tag6Padded.tautology.code)) := by
    apply I.consequence
    intro N ops pa ρ _
    exact translate ρ
  exact acceptFrom (.num source.code) (.num 0) (.num (B.tapeCode Tag6Padded.tape))
    (.num source.code) (.num Tag6Padded.tautology.code)
    shape inst translation Tag6Padded.verified

private theorem acceptedNumerals {n : Nat} (ρ : Fin n → M) :
    sat ρ (A.Outer.accepted I.fixedBackend (.num source.code) (.num 0)
      (.num (B.tapeCode Tag6Padded.tape))) := by
  have proof := A.Outer.proof_sub accepted (fun i : Fin 0 => (Fin.elim0 i : Term n))
  simpa only [A.Outer.accepted_sub,Term.sub] using sound proof ρ

/-- The acceptance member of the real six-slot local context is
discharged at these exact input coordinates. -/
theorem acceptedAt (ρ : Fin 6 → M)
    (form : ρ 5 = num source.code) (arguments : ρ 4 = num 0)
    (proofCode : ρ 3 = num (B.tapeCode Tag6Padded.tape)) :
    sat ρ I.datum.accepted.lift.lift.lift := by
  have witness : sat ρ (A.Outer.tri I.datum.accepted
      (.num (B.tapeCode Tag6Padded.tape)) (.num 0) (.num source.code)) := by
    change sat ρ ((A.Outer.accepted I.fixedBackend (.var 2) (.var 1) (.var 0)).sub
      (A.Outer.three (.num (B.tapeCode Tag6Padded.tape)) (.num 0) (.num source.code)))
    rw [A.Outer.accepted_sub]
    exact acceptedNumerals ρ
  have acceptedInputs := (I.Lines.ternary ρ I.datum.accepted
    (.num (B.tapeCode Tag6Padded.tape)) (.num 0) (.num source.code)).mp witness
  have env : (fun i : Fin 3 => ρ i.succ.succ.succ) =
      ext (num (B.tapeCode Tag6Padded.tape))
        (ext (num 0) (ext (num source.code) Fin.elim0)) := by
    funext i
    match i with
    | ⟨0,_⟩ => exact proofCode
    | ⟨1,_⟩ => exact arguments
    | ⟨2,_⟩ => exact form
    | ⟨i+3,hi⟩ => omega
  simp only [Form.lift,sat_sub]
  change sat (fun i : Fin 3 => ρ i.succ.succ.succ) I.datum.accepted
  rw [env]
  exact acceptedInputs

/-- Only the unchanged valuation and final trial are still hypotheses.
In particular acceptance is not an additional assumption. -/
theorem localContext {ρ : Fin 6 → M}
    (form : ρ 5 = num source.code) (arguments : ρ 4 = num 0)
    (proofCode : ρ 3 = num (B.tapeCode Tag6Padded.tape))
    (values : sat ρ (Time.diagram r.plan).values)
    (finalTrial : sat ρ (I.datum.finalAt (Time.diagram r.plan)).lift) :
    SatCtx ρ (Time.localCtx r.plan) := by
  have empty : SatCtx ρ [] := by simp [SatCtx]
  exact ((empty.cons (acceptedAt ρ form arguments proofCode)).cons finalTrial).cons values

theorem countercontext {ρ : Fin 6 → M}
    (form : ρ 5 = num source.code) (arguments : ρ 4 = num 0)
    (proofCode : ρ 3 = num (B.tapeCode Tag6Padded.tape))
    (values : sat ρ (Time.diagram r.plan).values)
    (finalTrial : sat ρ (I.datum.finalAt (Time.diagram r.plan)).lift) :
    SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) Pieces.ctx ∧
      sat (ext (num (B.tapeCode SubstFailure.tape)) ρ) (Pieces.Logic.tag 6) ∧
      ¬ sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (I.References.segmentValid truth) :=
  Tag6Padded.countercontext proofCode
    (localContext form arguments proofCode values finalTrial)

#print axioms sourceData
#print axioms accepted
#print axioms acceptedAt
#print axioms countercontext
end LTF.RULES.Tag6Accepted
