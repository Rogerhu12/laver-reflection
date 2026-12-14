import LTF.EXPORT.Catalogue
import LTF.EXPORT.LogicalRows
import LTF.B.Target

/-! The fixed generator is replayed with its counter equation. Its
conclusion and both numeral graphs are obtained from this same state;
no uniqueness assumption about arbitrary trace predicates is needed. -/
namespace LTF.EXPORT.Synchronized
open Laver.Arith
open LTF.B
open LTF.B.Internal

variable {n m : Nat} {Γ : Context n}

namespace Numeral
variable (cs : List Clause) (e : Unary)

def matrix (k q a b : Term n) : Form n :=
  .and (Horn.prov cs (ticket k a b)) (.eq q (packT 0 a (.num e.body.code)))

def bindB (k q a : Term n) : Form n :=
  .ex (matrix cs e k.lift q.lift a.lift (.var 0))

def graph (k q : Term n) : Form n :=
  .ex (bindB cs e k.lift q.lift (.var 0))

theorem sub_matrix (s : Sub n m) (k q a b : Term n) :
    (matrix cs e k q a b).sub s =
      matrix cs e (k.sub s) (q.sub s) (a.sub s) (b.sub s) := by
  simp only [matrix,Form.and,Form.sub,Horn.sub_prov,sub_ticket,sub_packT,Term.sub]

theorem sub_bindB (s : Sub n m) (k q a : Term n) :
    (bindB cs e k q a).sub s =
      bindB cs e (k.sub s) (q.sub s) (a.sub s) := by
  simp only [bindB,Form.ex,Form.sub,sub_matrix,up_term]
  rfl

theorem sub_graph (s : Sub n m) (k q : Term n) :
    (graph cs e k q).sub s = graph cs e (k.sub s) (q.sub s) := by
  simp only [graph,Form.ex,Form.sub,sub_bindB,up_term]
  rfl

theorem introduce (k q a b : Term n)
    (h : Proof Γ (Horn.prov cs (ticket k a b)))
    (eqn : Proof Γ (.eq q (packT 0 a (.num e.body.code)))) :
    Proof Γ (graph cs e k q) := by
  refine Proof.exI a ?_
  rw [Form.inst,sub_bindB,plug_term,plug_term]
  change Proof Γ (bindB cs e k q a)
  refine Proof.exI b ?_
  rw [Form.inst,sub_matrix,plug_term,plug_term,plug_term]
  exact .pair h eqn

theorem retime (i j a b : Term n) (eqn : Proof Γ (.eq j i))
    (h : Proof Γ (Horn.prov cs (ticket j a b))) :
    Proof Γ (Horn.prov cs (ticket i a b)) := by
  have p := Proof.replace (Horn.prov cs (ticket (.var 0) a.lift b.lift)) eqn
  simp only [Form.inst,Horn.sub_prov,sub_ticket,plug_term] at p
  exact p h

private theorem groundPack (a b : Nat) :
    PA (.eq (.num (packCode 0 a b)) (packT 0 (.num a) (.num b))) :=
  Order.flipEq (Raw.ground_eq (packT 0 (.num a) (.num b)) (ids 0))

theorem zero (seed : seedNum ∈ cs) :
    PA (graph cs e (.num 0) (.num (instanceAt e 0).code)) := by
  refine introduce cs e _ _ (.num (nm 0 0).code) (.num (nm 0 1).code)
    (seedNum_rule seed) ?_
  rw [instanceAt,pack_code]
  exact groundPack _ _

end Numeral

def synced (input : UpperInput) : Rel 9 where
  atV i v := .and ((Replay.safe (Replay.catalogue input)).atV i v) (.eq (v 0) i)
  subst s i v := by
    simp only [Form.and,Form.sub,(Replay.safe (Replay.catalogue input)).subst]

theorem start (input : UpperInput) :
    PA ((synced input).atV (.num 0) (Trace.first machine)) :=
  .pair (Replay.init input) (.refl _)

theorem step (input : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(synced input).atV i v]
      ((synced input).atV (next i) (Trace.step machine v)) := by
  have h := Proof.here ((synced input).atV i v) []
  exact .pair ((Proof.intro (Replay.advance input i v)).closed.mp h.fst)
    (Order.nextEq h.snd)

theorem total (input : UpperInput) : PA (synced input).total :=
  invariant machine (synced input) (start input) (step input)

theorem reach (input : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(synced input).atV i v] (Trace.reach machine i v) :=
  .fst (.fst (.here _ _))

theorem successor (input : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(synced input).atV i v]
      (Numeral.graph (Replay.catalogue input) sigmaHat (next i)
        ((expr Circuit.regs (X.goal sigmaHat)).sub v)) := by
  have h := Proof.here ((synced input).atV i v) []
  have old := Numeral.retime (Replay.catalogue input) i (v 0) (v 1) (v 2)
    h.snd h.fst.snd.fst
  have now := stepNum_rule (cs := Replay.catalogue input)
    (.tail _ (.tail _ (.head _))) i (v 1) (v 2) old
  exact Numeral.introduce _ _ _ _ _ _ now (.refl _)

def outputRelation (input : UpperInput) : OutRel where
  atO k d q := .and (accepts (Replay.catalogue input) d q)
    (Numeral.graph (Replay.catalogue input) sigmaHat k q)
  subst s k d q := by
    simp only [Form.and,Form.sub,sub_accepts,Numeral.sub_graph]

private theorem zero (input : UpperInput) :
    PA ((outputRelation input).atO (.num 0) (.num (d input 0)) (.num (sigmaCode 0))) := by
  refine .pair (Replay.base input) ?_
  have h := Numeral.zero (Replay.catalogue input) sigmaHat (.tail _ (.head _))
  rw [← translatePlug_sigma] at h
  exact h

private theorem finish (input : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(synced input).atV i v]
      ((outputRelation input).atO (next i)
        ((Circuit.output input).tape.sub v) ((Circuit.output input).out.sub v)) := by
  have h := Proof.here ((synced input).atV i v) []
  exact .pair ((Proof.intro (Replay.finish input i v)).closed.mp h.fst)
    (successor input i v)

theorem certified (input : UpperInput) :
    PA ((outputRelation input).certified input) :=
  output_transport input (synced input) (outputRelation input)
    (total input) (zero input) (reach input) (finish input)

open LTF.A.Model
open LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

/-- A small numeral ticket uses only seedNum and stepNum. -/
def NumeralTicket (k a b : M) : Prop :=
  sat (ext b (ext a (ext k Fin.elim0)))
    (Horn.prov numeralRules (ticket (.var 2) (.var 1) (.var 0)))

/-- Read only the small pack constructor while the fixed body code
remains an abstract parameter. -/
private theorem numeralParts (cs : List Clause) (e : Unary) (k d q : M)
    (h : sat (ext q (ext d (ext k Fin.elim0)))
      (Numeral.graph cs e (.var 2) (.var 0))) :
    ∃ a b,
      sat (ext b (ext a (ext q (ext d (ext k Fin.elim0)))))
        (Horn.prov cs (ticket (.var 4) (.var 1) (.var 0))) ∧
      q = Logical.packCode (num 0) a (num e.body.code) := by
  simp only [Numeral.graph,Numeral.bindB,Numeral.matrix,sat_ex,sat_and] at h
  obtain ⟨a,b,number,equation⟩ := h
  refine ⟨a,b,number,?_⟩
  change q = val (ext b (ext a (ext q (ext d (ext k Fin.elim0)))))
    (packT 0 (.var 1) (.num e.body.code)) at equation
  rw [Logical.valPack] at equation
  exact equation

/-- Change only the finite environment carrying the same numeral ticket.
Both argument terms are explicit, so elaboration never searches inside the
large catalogue while inferring a Horn argument. -/
private theorem compactTicket (k d q a b : M)
    (h : sat (ext b (ext a (ext q (ext d (ext k Fin.elim0)))))
      (Horn.prov numeralRules (ticket (.var 4) (.var 1) (.var 0)))) :
    NumeralTicket k a b := by
  apply (ticketAt (ext b (ext a (ext k Fin.elim0)))
    (ticket (.var 2) (.var 1) (.var 0))).mpr
  exact (ticketAt (ext b (ext a (ext q (ext d (ext k Fin.elim0)))))
    (ticket (.var 4) (.var 1) (.var 0))).mp h

theorem generated (input : UpperInput) (ground : Catalogue.GroundRows M)
    (scheme : SchemeRows M) (k : M) :
    ∃ d q a b,
      sat (ext q (ext d (ext k Fin.elim0)))
        (outputGraph input (.var 2) (.var 1) (.var 0)) ∧
      Built q ∧ NumeralTicket k a b ∧
      q = Logical.packCode (num 0) a (num sigmaHat.body.code) := by
  have h := sound (certified input) (Fin.elim0 : Fin 0 → M) k
  change sat (ext k Fin.elim0)
    (.ex (.ex (.and (outputGraph input (.var 2) (.var 1) (.var 0))
      (.and (accepts (Replay.catalogue input) (.var 1) (.var 0))
        (Numeral.graph (Replay.catalogue input) sigmaHat (.var 2) (.var 0)))))) at h
  simp only [sat_ex,sat_and] at h
  obtain ⟨d,q,graph,accepted,number⟩ := h
  have stable := Catalogue.stable input ground scheme (Logical.logicalRows (M := M))
  have built : Built q := fromFixed definableEvidence evidenceZero stable readEvidence
    (ext q (ext d (ext k Fin.elim0))) (.var 1) (.var 0) accepted
  obtain ⟨a,b,ticketIn,eqn⟩ := numeralParts (Replay.catalogue input) sigmaHat k d q number
  let ρ := ext b (ext a (ext q (ext d (ext k (M := M) Fin.elim0))))
  have evidence := hornElim definableEvidence evidenceZero stable ρ
    (ticket (.var 4) (.var 1) (.var 0)) ticketIn
  have small := readTicket ρ (.var 4) (.var 1) (.var 0) evidence
  have actual : NumeralTicket k a b := compactTicket k d q a b small
  refine ⟨d,q,a,b,graph,built,actual,?_⟩
  exact eqn

#check certified
#check generated
#print axioms certified
#print axioms generated
end LTF.EXPORT.Synchronized
