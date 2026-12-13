import LTF.A.Period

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

end LTF.A.Period
