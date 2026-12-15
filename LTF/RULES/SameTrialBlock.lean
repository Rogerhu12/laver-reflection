import LTF.H6.Bypass
import LTF.H6.Special

/-! A common reading for the original trial and arithmetic datum.
The block fields may change together, while the trial predicate, hit,
checker, count and arithmetic output remain the existing ones.
The three block obligations are explicit. The distinguished translation
is discharged using its two actual instance witnesses, independently
of the chosen reading. No Origin is supplied here. -/
namespace LTF.RULES.SameTrial
open Laver.Arith
open LTF.A.Model
open LTF.H6
open LTF.F.Internal
open LTF.F.Joint
open LTF.F.Joint.Decode hiding truth
open LTF.I.Lines (interpreted)

/-- All formula fields that must be changed together. -/
structure Reader where
  predicate : Form 7
  level : Form 9
  block : Block.Data
  extra : Form 8

def Reader.test (R : Reader) : Form 8 := linked R.extra R.block

def Reader.item (R : Reader) : Form 5 :=
  .and (.and I.datum.trial (.neg I.datum.hit))
    (Valuation.allNames (groups R.test))

def Reader.reading (R : Reader) : I.Lines.Reading :=
  LTF.F.Joint.Decode.reading R.item R.test R.predicate R.level

/-- The same recognition branch, with the common reading in its last
conjunct. Its two instance witnesses are not replaced. -/
def special (predicate : Form 7) : Form 6 :=
  .ex (.ex (.and (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1))
    (.and (A.Outer.bin (I.Translation.special (.var 0) (.var 1)) (.var 1) (.var 0))
      (F.Internal.skip predicate))))

structure BlockRules (R : Reader) : Prop where
  beginning : Proof (semanticCtx R.predicate)
    (.imp (.neg (special R.predicate).lift.lift.lift) (Block.beginBlock R.block))
  opening : Proof (semanticCtx R.predicate) (Block.openBinder R.block)
  matrix : Proof (semanticCtx R.predicate) (Block.matrix R.block)

def ordinary (R : Reader) : Context 6 :=
  .neg (special R.predicate) :: interpreted R.predicate :: Time.localCtx R.reading.plan

variable {M : Type} [Ops M] [IsPA M]

/-- The new sign is not used to establish the special arithmetic
conclusion. Recognition of the same closed instance suffices. -/
theorem specialPayload (predicate : Form 7) (ρ : Fin 6 → M)
    (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence)
    (sp : sat ρ (special predicate)) : H.Payload (ρ 5) (ρ 4) := by
  rw [special,sat_ex] at sp
  obtain ⟨u,h⟩ := sp
  obtain ⟨q,h⟩ := (sat_ex ..).mp h
  obtain ⟨inst,rest⟩ := (sat_and ..).mp h
  have first : H6.Special.Instance (ρ 5) (ρ 4) u :=
    H6.Special.decode _ _ _ _ inst
  have recognized := ((sat_and ..).mp rest).1
  rw [A.Outer.bin,sat_sub,I.Translation.special,sat_ex] at recognized
  obtain ⟨k,hk⟩ := recognized
  have fixed : H6.Special.Instance (num A.sigmaBlock.code) (pair k (num 0)) u :=
    H6.Special.decode _ _ _ _ ((sat_and ..).mp hk).1
  exact H6.Special.realize ltH first fixed

theorem stamp (R : Reader) (rules : BlockRules R) :
    Proof (Block.compatible R.block graphs ::
      .neg (special R.predicate).lift.lift.lift :: semanticCtx R.predicate)
      (Block.stamp graphs) := by
  apply Block.transfer R.block graphs F.Joint.order
  · exact ((rules.beginning.more _).mp (.here _ _)).more _
  · exact (rules.opening.more _).more _
  · exact (rules.matrix.more _).more _
  · exact .here _ _

/-- One actual loaded list, mask and assignment yield every observation
at the original count. -/
theorem observe (R : Reader) (rules : BlockRules R) :
    Proof (ordinary R) observations := by
  apply I.consequence
  intro N _ _ ρ ctx
  let p := R.reading.plan
  have c : SatCtx ρ (Time.localCtx p) := pop (pop ctx)
  have len := Time.longEnough p ρ c
  have pos := lt_of_le_of_lt (zero_le _) len
  have ok : sat ρ (Valuation.numeric (groups R.test)) := c _ (.head _)
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,loaded⟩ := ok
  have hist := Time.histories R.test ρ u loaded len
  have lab := Time.labels R.test ρ u loaded len
  obtain ⟨B,p₀,v,t,m,mask,b,hc,hz,seen,checked⟩ := profile R.test ρ u loaded pos
  have compatible := linkAt R.extra R.block ρ u t m loaded pos b
  have interp : sat ρ (interpreted R.predicate) := ctx _ (.tail _ (.head _))
  have accepted : sat ρ I.datum.accepted.lift.lift.lift :=
    c _ (.tail _ (.tail _ (.head _)))
  have semantic : SatCtx (ext m (ext t (ext u ρ))) (semanticCtx R.predicate) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · rw [sat_lift,sat_lift,sat_lift]
          exact accepted
      · rw [sat_lift,sat_lift,sat_lift]
        exact interp
    · exact b
  have regular : sat (ext m (ext t (ext u ρ)))
      (.neg (special R.predicate).lift.lift.lift) := by
    rw [sat,sat_lift,sat_lift,sat_lift]
    exact ctx _ (.head _)
  have yes := bitAt ρ u t m B p₀ v mask
    (soundCtx (stamp R rules) _ ((semantic.cons regular).cons compatible))
  rw [observations,Packet.reads,sat_and,sat_and]
  refine ⟨?_,hist,lab⟩
  simp only [Cells.evidence,sat_ex,sat_and,signAt,sat,Paths.get,sat_sub,
    tableAt,val]
  exact ⟨B,p₀,v,t,m,b,hc,hz,seen,yes,checked⟩

theorem decodeTrial (R : Reader) (rules : BlockRules R) :
    Proof (ordinary R) (Finite.data I.datum) := by
  have trial : Proof (Time.localCtx R.reading.plan) I.datum.trial.lift :=
    (Time.finalAt R.reading.plan).snd.fst.fst
  apply I.consequence
  intro N _ _ ρ ctx
  have withTrial : SatCtx ρ [I.datum.trial.lift] :=
    SatCtx.cons (fun _ h => (List.not_mem_nil h).elim)
      (soundCtx trial ρ (pop (pop ctx)))
  exact soundCtx readSame ρ (withTrial.cons (soundCtx (observe R rules) ρ ctx))

/-- The old common reading is an exact instance of this interface. -/
def original : Reader := ⟨H6.truth,H6.level,H6.block,H6.extra⟩

theorem originalReading : original.reading = H6.r := rfl
theorem originalSpecial : special original.predicate = H6.Binders.special := rfl

theorem originalBlocks : BlockRules original :=
  ⟨H6.Binders.start,H6.Binders.one,H6.Binders.endAt⟩

#print axioms specialPayload
#print axioms observe
#print axioms decodeTrial
#print axioms originalBlocks
end LTF.RULES.SameTrial
