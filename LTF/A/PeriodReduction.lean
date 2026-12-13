import LTF.A.Period
import LTF.I.Consequence

/-! Relate the packet check to the uniform period writer and to the
implementation-to-independent conversion. All variables are PA slots. -/
namespace LTF.A.Period
open Laver.Arith (PA Proof Form)
open Outer (Args bin fixed single instanceGraph compose form_comp)
open I.Direct (independent implementation Recode newRow)

/-- Select (v,u,e,[k],fixed) in (v,e,u,k). -/
def writerRow : Args 5 4 := fun i =>
  match i.val with
  | 0 => .var 0
  | 1 => .var 2
  | 2 => .var 1
  | 3 => single (.var 3)
  | _ => fixed

private def output {n : Nat} (s : Args 5 (n+2)) : Form n :=
  .ex (.ex (.and (independent.translate.sub s) (independent.proof.sub s)))

private theorem output_sub {n m : Nat} (s : Args 5 (n+2)) (t : Args n m) :
    (output s).sub t = output (compose t.up.up s) := by
  simp only [output, Form.ex, Form.and, Form.sub, form_comp]

/-- The uniform writer of R1, in slots (u,k). The witnesses e,v must
check the independent translation of that very u. -/
def writer : Form 2 :=
  .imp (instanceGraph fixed (single (.var 1)) (.var 0)) (output writerRow)

def Uniform : Prop := PA (.all (.all writer))

-- Insert the generated conclusion and proof between u and k.
private def insertPacket : Args 2 4 :=
  compose (Laver.Arith.Sub.shift 2).up (Laver.Arith.Sub.shift 1).up

private theorem insert_row : compose insertPacket.up.up writerRow = row := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
  | ⟨j+5,h⟩ => omega

private theorem writer_sub : writer.sub insertPacket =
    .imp (instanceGraph fixed (single (.var 3)) (.var 0)) (output row) := by
  rw [writer, Form.sub, Outer.instance_sub, output_sub, insert_row]
  rfl

theorem tapeOfUniform (c : B.UpperInput) (h : Uniform) : Tape c := by
  have w : Proof [] writer := Proof.fresh (Proof.fresh h)
  have use := Outer.proof_sub w insertPacket
  rw [writer_sub] at use
  apply Proof.intro
  apply Proof.intro
  apply Proof.intro
  exact (use.closed.mp (.here _ _)).more _

private theorem packetWriter (c : B.UpperInput) (h : Tape c) :
    Proof [I.Scan.packet c] (Form.all writer).lift.lift := by
  have eq : (Form.all writer).lift.lift = .all (writer.sub insertPacket) := by
    simp only [Form.lift, Form.sub, form_comp, insertPacket]
  rw [eq, writer_sub]
  apply Proof.gen
  apply Proof.intro
  have emitted := Outer.wk (Proof.here (I.Scan.packet c) []).fst
  have tr := Proof.intro (Proof.intro (I.translateOutput I.Translate.ordinary c))
  have ht := ((tr.closed.mp emitted).more _).mp (.here _ _)
  exact (((h.closed.mp (.here _ _)).more _).mp (.here _ _)).mp ht

/-- Eliminate both output witnesses of the same c under the universal
exponent. The instance u is still arbitrary when the packet is used. -/
theorem uniformOfTape (c : B.UpperInput) (h : Tape c) : Uniform := by
  have g : PA (.all (.ex (.ex (I.Scan.packet c)))) := B.generator_PA c
  apply Proof.gen
  refine Proof.exE (Proof.fresh g) (Proof.exE (.here _ _) ?_)
  exact (Proof.intro (packetWriter c h)).closed.mp (.here _ _)

theorem tape_iff_uniform (c : B.UpperInput) : Tape c ↔ Uniform :=
  ⟨uniformOfTape c, tapeOfUniform c⟩

-- Specialize (q,u,d,a,b) to the context (u,q,d,k).
private def packetArgs : Args 5 4 := fun i =>
  match i.val with
  | 0 => .var 1
  | 1 => .var 0
  | 2 => .var 2
  | 3 => single (.var 3)
  | _ => fixed

private theorem reindex : compose packetArgs.up.up newRow = row := by
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
  | ⟨j+5,h⟩ => omega

private theorem specializeRecode (ic : Recode implementation independent) :
    Proof [] (.imp (instanceGraph fixed (single (.var 3)) (.var 0))
      (.imp (bin I.fixedBackend.translate (.var 0) (.var 1))
        (.imp (bin B.prfTE (.var 2) (.var 1)) (output row)))) := by
  change Proof [] (.imp (Outer.shape (.var 2) (.var 1)).lift.lift
    (.imp (instanceGraph (.var 4) (.var 3) (.var 1))
      (.imp (bin I.fixedBackend.translate (.var 1) (.var 0))
        (.imp (bin B.prfTE (.var 2) (.var 0)) (output newRow))))) at ic
  have z := Outer.proof_sub ic packetArgs
  simp only [Form.lift, Form.sub, Outer.shape_sub, Outer.instance_sub,
    Outer.bin_sub, output_sub, reindex] at z
  exact z.mp (Outer.shape_one sigmaBlock (.var 3))

/-- H5's ic suffices on generated outputs. Use the proof check of the
actual packet, without assuming a translation or proof for a different u. -/
theorem tapeOfRecode (c : B.UpperInput) (ic : Recode implementation independent) :
    Tape c := by
  have hv := Outer.wk (I.Scan.verified c)
  rw [Form.lift, Outer.bin_sub] at hv
  apply Proof.intro
  apply Proof.intro
  apply Proof.intro
  exact ((((specializeRecode ic).closed.mp (.here _ _)).more _).mp (.here _ _)).mp
    ((hv.more _).more _)

/-! Split H5's general conversion at recognition of the arithmetic
instance u. This test is independent of the presentation by b,a. -/

/-- The non-period obligation in slots (q,u,d,a,b). -/
def Ordinary : Prop :=
  Proof [] (.imp implementation.shape.lift.lift (.imp implementation.inst
    (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp (bin I.Translate.ordinary (.var 1) (.var 0))
        (.imp implementation.proof (output newRow))))))

-- With k opened in front of (q,u,d,a,b), select (u,k).
private def fromRecognized : Args 2 6 := Outer.two (.var 2) (.var 0)

-- Both independent predicates ignore the two outer slots a,b. Check
-- their support once, before substituting the large arithmetic terms.
private def innerTerm {n : Nat} : Laver.Arith.Term n → Bool
  | .var i => decide (i.val + 2 < n)
  | .num _ => true
  | .add x y | .mul x y | .pow x y => innerTerm x && innerTerm y

private def inner {n : Nat} : Form n → Bool
  | .eq x y | .lt x y => innerTerm x && innerTerm y
  | .neg p | .all p => inner p
  | .imp p q => inner p && inner q

private def agree {n m : Nat} (s t : Args n m) :=
  ∀ i : Fin n, i.val + 2 < n → s i = t i

private theorem agreeTerm {n m : Nat} {s t : Args n m} (e : agree s t)
    (x : Laver.Arith.Term n) (h : innerTerm x = true) : x.sub s = x.sub t := by
  induction x with
  | var i => exact e i (of_decide_eq_true h)
  | num => rfl
  | add x y ih jh | mul x y ih jh | pow x y ih jh =>
    simp only [innerTerm, Bool.and_eq_true] at h
    simp only [Laver.Arith.Term.sub, ih h.1, jh h.2]

private theorem agreeForm {n m : Nat} (p : Form n) (h : inner p = true)
    {s t : Args n m} (e : agree s t) : p.sub s = p.sub t := by
  induction p generalizing m with
  | eq x y | lt x y =>
    simp only [inner, Bool.and_eq_true] at h
    simp only [Form.sub, agreeTerm e x h.1, agreeTerm e y h.2]
  | neg p ih => exact congrArg Form.neg (ih h e)
  | imp p q ih jh =>
    simp only [inner, Bool.and_eq_true] at h
    simp only [Form.sub, ih h.1 e, jh h.2 e]
  | all p ih =>
    rw [Form.sub, Form.sub]
    apply congrArg Form.all
    apply ih h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro _; rfl
    · intro hj
      exact congrArg Laver.Arith.Term.lift (e j (Nat.lt_of_succ_lt_succ hj))

set_option maxRecDepth 8192 in
private theorem translationInner : inner independent.translate = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem proofInner : inner independent.proof = true := by decide +kernel

private theorem sameOutput :
    output (compose fromRecognized.up.up writerRow) =
      output (compose (Laver.Arith.Sub.shift 5).up.up newRow) := by
  have e : agree (compose fromRecognized.up.up writerRow)
      (compose (Laver.Arith.Sub.shift 5).up.up newRow) := by
    intro i hi
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    | ⟨j+3,h⟩ =>
      change j + 3 + 2 < 5 at hi
      omega
  unfold output
  rw [agreeForm _ translationInner e, agreeForm _ proofInner e]

theorem onRecognized (h : Uniform) :
    Proof [] (.imp (I.Translation.recognized (.var 1)) (output newRow)) := by
  have w : Proof [] writer := Proof.fresh (Proof.fresh h)
  have atU := Outer.proof_sub w fromRecognized
  rw [writer, Form.sub, Outer.instance_sub, output_sub, sameOutput, ← output_sub] at atU
  apply Proof.intro
  refine Proof.exE (.here _ _) ?_
  exact atU.closed.mp (.here _ _)

private theorem translation_eq :
    implementation.translate =
      I.Translation.select I.Translate.ordinary (.var 1) (.var 0) := by
  change bin (I.translation I.Translate.ordinary) (.var 1) (.var 0) = _
  rw [bin, I.translation, I.Translation.sub_select]
  rfl

open Model in
theorem ordinaryOfRecode (ic : Recode implementation independent) : Ordinary := by
  apply I.consequence
  intro M _ _ ρ _ shape inst nr tr pf
  have t : sat ρ implementation.translate := by
    rw [translation_eq, I.Translation.select]
    intro _
    exact (sat_and ..).mpr ⟨nr,tr⟩
  exact sound ic ρ shape inst t pf

open Model in
theorem recodeOfUniform (h : Uniform) (ordinary : Ordinary) :
    Recode implementation independent := by
  apply I.consequence
  intro M _ _ ρ _ shape inst tr pf
  rw [translation_eq, I.Translation.select] at tr
  by_cases hs : sat ρ (I.Translation.special (.var 1) (.var 0))
  · rw [I.Translation.special, sat_ex] at hs
    obtain ⟨k,hk⟩ := hs
    apply sound (onRecognized h) ρ
    rw [I.Translation.recognized, sat_ex]
    exact ⟨k,((sat_and ..).mp hk).1⟩
  · have rest : sat ρ (.and (.neg (I.Translation.recognized (.var 1)))
        (bin I.Translate.ordinary (.var 1) (.var 0))) := tr hs
    obtain ⟨nr,o⟩ := (sat_and ..).mp rest
    exact sound ordinary ρ shape inst nr o pf

/-- Precisely the extra obligation if H5 retains its full ic field. -/
theorem recode_iff (c : B.UpperInput) :
    Recode implementation independent ↔ Tape c ∧ Ordinary :=
  ⟨fun ic => ⟨tapeOfRecode c ic, ordinaryOfRecode ic⟩,
    fun p => recodeOfUniform (uniformOfTape c p.1) p.2⟩

end LTF.A.Period
