import LTF.A.DirectBridge
import LTF.H.ReadTruth
import LTF.H.Substitution
import LTF.I.Assembly

/-! The upper implication uses one generator and one arithmetic block.
The lower implication still converts arbitrary independent proof tapes. -/
namespace LTF.A.Period
open Laver.Arith (PA Proof Form ltSentence sigma)
open Outer (fixed single instanceGraph bin)
open LTF.I (fixedBackend reflection)
open LTF.I.Direct (independent implementation Parts Recode)
open Model Model.Sequence

/-- From (v,e,u,q,d,k) select (v,u,e,[k],fixed).
Here q,d are B's conclusion and tape, v,e the new conclusion and tape.
In particular the independent translation is applied to the original u. -/
def row : Laver.Arith.Sub 5 6 := fun i =>
  match i.val with
  | 0 => .var 0
  | 1 => .var 2
  | 2 => .var 1
  | 3 => single (.var 5)
  | _ => fixed

/-- The only tape conversion used by the upper proof. The packet in
(q,d,k) includes both the output graph of c and B's check at d,q.
The input context is (u,q,d,k). The two new witnesses are e then v. -/
def Tape (c : B.UpperInput) : Prop :=
  Proof [] (.imp (I.Scan.packet c).lift
    (.imp (instanceGraph fixed (single (.var 3)) (.var 0))
      (.imp (bin fixedBackend.translate (.var 0) (.var 1))
        (.ex (.ex (.and (independent.translate.sub row) (independent.proof.sub row)))))))

section
variable {M : Type} [Ops M]

private def source (k : M) :=
  ext (pair k (num 0)) (ext (num sigmaBlock.code) (M := M) Fin.elim0)

private theorem sat_row (p : Form 5) (k d q u e v : M) :
    sat (ext v (ext e (ext u (ext q (ext d (ext k Fin.elim0)))))) (p.sub row) ↔
      sat (ext v (ext u (ext e (source k)))) p := by
  rw [sat_sub]
  have eq : (fun i => val (ext v (ext e (ext u (ext q (ext d (ext k Fin.elim0))))))
      (row i)) = ext v (ext u (ext e (source k))) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    | ⟨i+5,h⟩ => omega
  rw [eq]

/-- Plug the fixed block, the singleton and a spare copy of k into
the three slots of the implementation. -/
private def one : Laver.Arith.Sub 3 1 :=
  Outer.three (.var 0) (single (.var 0)) fixed

private theorem at_fixed (k : M) (p : Form 3) :
    sat (ext k Fin.elim0) (p.sub one) ↔ sat (ext k (source k)) p := by
  rw [sat_sub]
  have eq : (fun i => val (ext k Fin.elim0) (one i)) = ext k (source k) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    | ⟨i+3,h⟩ => omega
  rw [eq]

variable [IsPA M]

private theorem read_fixed (k e : M) (h : sat (ext e (source k)) independent.truth) :
    sat (ext k Fin.elim0) sigma := by
  have hs : sat (ext k (source k)) implementation.shape := by
    apply (at_fixed k _).mp
    change sat (ext k Fin.elim0) ((Outer.shape (.var 2) (.var 1)).sub one)
    rw [Outer.shape_sub]
    exact sound (Proof.fresh Outer.shape_sigma) (ext k Fin.elim0)
  have read := sound H.readTruthRev (ext e (ext k (source k)))
  rw [sat, sat_lift, sat, sat_sub, sat_lift] at read
  have eq : (fun i => val (ext e (ext k (source k))) (I.Direct.newTape i)) =
      ext e (source k) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [eq] at read
  have ht := (at_fixed k implementation.truth).mpr (read hs h)
  change sat (ext k Fin.elim0) ((Outer.truth (.var 2) (.var 1)).sub one) at ht
  rw [Outer.truth_sub] at ht
  have law := sound (Proof.fresh Outer.truthEquation).fst (ext k Fin.elim0)
  exact law ht

/-- Supply the independent shape and instance from the very same
substitution witness. Neither depends on the new proof number. -/
private theorem inputs (k u e v : M)
    (h : sat (ext u (ext k Fin.elim0))
      (instanceGraph fixed (single (.var 1)) (.var 0))) :
    sat (ext e (source k)) independent.shape ∧
    sat (ext v (ext u (ext e (source k)))) independent.inst := by
  have hu : Instance (num sigmaBlock.code) (pair k (num 0)) u :=
    convert _ _ _ _ h
  exact ⟨(e_form (ext e (source k)) (stable_slot (by decide : 0 < 3))
      (stable_slot (by decide : 1 < 3))).mpr ⟨u,hu⟩,
    (e_inst (ext v (ext u (ext e (source k)))) (stable_slot (by decide : 0 < 5))
      (stable_slot (by decide : 1 < 5)) (stable_slot (by decide : 3 < 5))).mpr hu⟩

private theorem apply_packet (c : B.UpperInput) (changeTape : Tape c)
    (k d q : M) (h : sat (ext q (ext d (ext k Fin.elim0))) (I.Scan.packet c))
    (rf : sat (M := M) Fin.elim0 independent.sentence) :
    sat (ext k Fin.elim0) sigma := by
  have total := sound (M := M) I.substituteFixed Fin.elim0
  rw [sat] at total
  obtain ⟨u,inst⟩ := (sat_ex ..).mp (total k)
  let ρ := ext u (ext q (ext d (ext k (M := M) Fin.elim0)))
  have hu : sat ρ (instanceGraph fixed (single (.var 3)) (.var 0)) :=
    (sat_instanceGraph ..).mpr ((sat_instanceGraph ..).mp inst)
  have ht := sound (Proof.intro (Proof.intro
    (I.translateOutput I.Translate.ordinary c))) ρ
  have conv := sound changeTape ρ
  simp only [ρ,sat,sat_lift,sat_ex,sat_and,sat_row] at conv ht
  obtain ⟨e,v,tr,pf⟩ := conv h hu (ht ((sat_and ..).mp h).1 hu)
  obtain ⟨shape,sub⟩ := inputs k u e v inst
  simp only [Parts.sentence,sat,sat_and,sat_ex] at rf
  exact read_fixed k e
    (rf (num sigmaBlock.code) (pair k (num 0)) e ⟨shape,u,v,sub,tr,pf⟩)

end

/-- A single checked ZF tape and its conversion on generated outputs
suffice for every internal exponent of the independent LT sentence. -/
theorem upper (c : B.UpperInput) (changeTape : Tape c) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) := by
  rw [I.Direct.first_return, ← I.Direct.right_sentence]
  apply completeness
  intro M _ _
  rw [sat,ltSentence,sat]
  intro rf k
  have gen := sound (M := M) (B.generator_PA c) Fin.elim0
  simp only [B.generated,sat,sat_ex] at gen
  obtain ⟨d,q,h⟩ := gen k
  exact apply_packet c changeTape k d q h rf

/-- The transfer here is uniform in b,a,d. No period restriction is
placed on either the incoming tape or the truth readback. -/
theorem lower (impl : PA (.imp ltSentence reflection))
    (hc : Recode independent implementation) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) := by
  have conv := I.Direct.transfer _ _ H.formation H.substitution hc H.readTruth
  rw [I.Direct.left_sentence, I.Direct.right_sentence] at conv
  rw [I.Direct.first_return]
  exact impl.chain conv

theorem assemble (p : I.Plan) (d : I.Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial)
    (hc : Recode independent implementation)
    (c : B.UpperInput) (changeTape : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (lower (p.lower d extend zero move tail matrix names initial) hc)
    (upper c changeTape)

#check upper
#check assemble
#print axioms upper
#print axioms lower
#print axioms assemble

end LTF.A.Period
