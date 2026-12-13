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

variable [IsPA M]

/-- Read the independent trace at the fixed block and the singleton.
Slot zero in the implementation truth predicate is unused. -/
private theorem read_fixed (k e : M) (h : sat (ext e (source k)) independent.truth) :
    sat (ext k Fin.elim0) sigma := by
  obtain ⟨form,tr⟩ := (H.independent_truth _).mp h
  let ρ := ext k (M := M) Fin.elim0
  let s : Laver.Arith.Sub 3 1 := Outer.three (.var 0) (single (.var 0)) fixed
  have hs := H.shape_of_success _ form (fun i => val ρ (s i)) rfl rfl
  have ht := (sat_sub ρ s implementation.truth).mpr (H.read_payload _ hs tr)
  change sat ρ ((Outer.truth (.var 2) (.var 1)).sub s) at ht
  rw [Outer.truth_sub] at ht
  exact sound (Proof.fresh Outer.truthEquation).fst ρ ht

/-- Supply the independent shape and instance from the very same
substitution witness. Neither depends on the new proof number. -/
private theorem inputs (k d q u e v : M)
    (h : sat (ext u (ext q (ext d (ext k Fin.elim0))))
      (instanceGraph fixed (single (.var 3)) (.var 0))) :
    sat (ext e (source k)) independent.shape ∧
    sat (ext v (ext u (ext e (source k)))) independent.inst := by
  have hu : Instance (num sigmaBlock.code) (pair k (num 0)) u :=
    convert _ _ _ _ h
  exact ⟨(e_form (ext e (source k)) (stable_slot (by decide : 0 < 3))
      (stable_slot (by decide : 1 < 3))).mpr ⟨u,hu⟩,
    (e_inst (ext v (ext u (ext e (source k)))) (stable_slot (by decide : 0 < 5))
      (stable_slot (by decide : 1 < 5)) (stable_slot (by decide : 3 < 5))).mpr hu⟩

/-- Discharge the translation premise before unfolding either checker. -/
private theorem packet_step {a b : Form 3} {i t g : Form 4}
    (get : Proof [a] b) (tr : Proof [i, b.lift] t)
    (code : Proof [] (.imp a.lift (.imp i (.imp t g))))
    (ρ : Fin 3 → M) (u : M) (h : sat ρ a) (hi : sat (ext u ρ) i) :
    sat (ext u ρ) g := by
  have ht := sound (Proof.intro (Proof.intro tr)) (ext u ρ)
  have hc := sound code (ext u ρ)
  simp only [sat,sat_lift] at ht hc
  exact hc h hi (ht (sound (Proof.intro get) ρ h) hi)

omit [IsPA M] in
private theorem reflect_at (p : Parts) (r : sat (M := M) Fin.elim0 p.sentence)
    (b a e u v : M) (hs : sat (ext e (ext a (ext b Fin.elim0))) p.shape)
    (hi : sat (ext v (ext u (ext e (ext a (ext b Fin.elim0))))) p.inst)
    (ht : sat (ext v (ext u (ext e (ext a (ext b Fin.elim0))))) p.translate)
    (hp : sat (ext v (ext u (ext e (ext a (ext b Fin.elim0))))) p.proof) :
    sat (ext e (ext a (ext b Fin.elim0))) p.truth := by
  simp only [Parts.sentence,sat,sat_and,sat_ex] at r
  exact r b a e ⟨hs,u,v,hi,ht,hp⟩

private theorem read_row (k d q u : M)
    (inst : sat (ext u (ext q (ext d (ext k Fin.elim0))))
      (instanceGraph fixed (single (.var 3)) (.var 0)))
    (out : sat (ext u (ext q (ext d (ext k Fin.elim0))))
      (.ex (.ex (.and (independent.translate.sub row) (independent.proof.sub row)))))
    (rf : sat (M := M) Fin.elim0 independent.sentence) :
    sat (ext k Fin.elim0) sigma := by
  simp only [sat_ex,sat_and,sat_row] at out
  obtain ⟨e,v,tr,pf⟩ := out
  obtain ⟨shape,sub⟩ := inputs k d q u e v inst
  exact read_fixed k e (reflect_at independent rf (num sigmaBlock.code)
    (pair k (num 0)) e u v shape sub tr pf)

private theorem translate_fixed : I.TranslateOutput fixedBackend.translate :=
  I.translateOutput I.Translate.ordinary

private theorem emitted_of_packet (c : B.UpperInput) :
    Proof [I.Scan.packet c] (I.emitted c) :=
  (Proof.here (I.Scan.packet c) []).fst

/-- Put the exponent in slot two before selecting the instance.
The two extra slots already hold both generator outputs. -/
private theorem in_packet :
    Proof (n := 3) [] (.ex (instanceGraph fixed (single (.var 3)) (.var 0))) := by
  have h : Proof (n := 1) [] (.ex (instanceGraph fixed (single (.var 1)) (.var 0))) :=
    Proof.fresh I.substituteFixed
  have w := Outer.proof_sub h (m := 3) (fun _ => .var 2)
  simp only [Form.ex, Form.sub, Outer.instance_sub] at w
  exact w

private theorem apply_packet (c : B.UpperInput) (changeTape : Tape c)
    (k d q : M) (h : sat (ext q (ext d (ext k Fin.elim0))) (I.Scan.packet c))
    (rf : sat (M := M) Fin.elim0 independent.sentence) :
    sat (ext k Fin.elim0) sigma := by
  let ρ := ext q (ext d (ext k (M := M) Fin.elim0))
  obtain ⟨u,hu⟩ := (sat_ex ..).mp (sound in_packet ρ)
  refine read_row k d q u hu ?_ rf
  exact packet_step (emitted_of_packet c) (translate_fixed c) changeTape ρ u h hu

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
  have packet : PA (.all (.ex (.ex (I.Scan.packet c)))) := B.generator_PA c
  have gen := sound (M := M) packet Fin.elim0
  simp only [sat,sat_ex] at gen
  obtain ⟨d,q,h⟩ := gen k
  exact apply_packet c changeTape k d q h rf

/-- The transfer here is uniform in b,a,d. No period restriction is
placed on either the incoming tape or the truth readback. -/
theorem lower (impl : PA (.imp ltSentence reflection))
    (hc : Recode independent implementation) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) := by
  have hconv := I.Direct.transfer _ _ H.formation H.substitution hc H.readTruth
  rw [I.Direct.left_sentence, I.Direct.right_sentence] at hconv
  rw [I.Direct.first_return]
  exact impl.chain hconv

theorem assemble (p : I.Plan) (d : I.Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial)
    (hc : Recode independent implementation)
    (c : B.UpperInput) (changeTape : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (lower (p.lower d extend zero move tail matrix names initial) hc)
    (upper c changeTape)

#check upper
#check lower
#check assemble
#print axioms upper
#print axioms lower
#print axioms assemble

end LTF.A.Period
