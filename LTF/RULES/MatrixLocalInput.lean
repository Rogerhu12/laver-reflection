import LTF.TOP3.MatrixEquality
import LTF.TOP3.MatrixPicked

/-! Recover the actual Matrix book from the original local trial,
without a selected scheme row. The construction below supplies all
logical origin rates. It makes no fullTime-route assertion. -/
namespace LTF.RULES.MatrixInput
open Laver.Arith LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.I.References
open LTF.TOP3
open LTF.TOP3.Command
open LTF.TOP3.Command.Age
open LTF.TOP3.Command.Age.Matrix
open LTF.TOP3.Command.Relative (Scale Look spanSize)
open LTF.TOP3.Command.Heredity (Rows Graded)
open LTF.TOP3.Command.Syntax (peak limit)

variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X b d q : M} {T : Table s t} {P : Slots T h M}
  {raw : M → M → M → Prop}

/-- The fixed height reserve needs no lower bound on the peak.
Small limits fit inside the existing 323 positions directly. -/
theorem reserveHeight (ok : Checked d q) :
    le (add (S (S (S (add (limit d) (limit d))))) (S (peak d)))
      (add d (num 323)) := by
  have base : le (peak d) (limit d) :=
    le_trans (le_add_right ..) (Syntax.towerLow _)
  have large (four : le (num 4) (limit d)) :
      le (add (S (S (S (add (limit d) (limit d))))) (S (peak d)))
        (add d (num 323)) := by
    have a := le_trans (add_le_add_left base (add (limit d) (limit d)))
      (le_trans (Syntax.tripleBound four) (Syntax.limitLow ok))
    have f := Wire.plusMono a (le_of_lt (num_lt.mpr (by decide : 4 < 323)))
    rw [numeral 3,numeral 2,numeral 1,numeral 0,
      add_succ,add_succ,add_succ,add_succ,add_zero] at f
    rw [add_succ,succ_add,succ_add,succ_add]
    exact f
  rcases lt_trichotomy (num 4) (limit d) with a | e | a
  · exact large (.inl a)
  · exact large (.inr e)
  have small : le (limit d) (num 3) := by
    rw [numeral 3] at a
    exact lt_succ.mp a
  have bound : le (add (add (limit d) (limit d)) (peak d)) (num 9) := by
    have f := Wire.plusMono (Wire.plusMono small small) (le_trans base small)
    simpa only [← num_add] using f
  have f := Wire.succMono (Wire.succMono (Wire.succMono (Wire.succMono bound)))
  have low : le (add (S (S (S (add (limit d) (limit d))))) (S (peak d))) (num 13) := by
    simpa only [add_succ,succ_add,← numeral] using f
  exact le_trans low (le_trans (le_of_lt (num_lt.mpr (by decide : 13 < 323)))
    (le_add_left ..))

theorem height (ok : Checked d q) (high : lt (add d (num 323)) H) :
    le (add (ceiling d) (S (S (peak d)))) H := by
  have a := reserveHeight ok
  have e : ceiling d = S (S (S (add (limit d) (limit d)))) := by
    rw [ceiling,Relative.spanSucc,spanSize]
  rw [add_succ,e]
  exact succ_le_of_lt (lt_of_le_of_lt a high)

/-- One book and one table, fixed before choosing a logical occurrence. -/
def WrittenLogic (L : Series T h H l) (p : Env.Finite P b)
    (E : Rows P raw) (A : Look P raw) (d : M) :=
  ∃ J : Scale L E A (S (limit d)), ∃ U : M → M → Prop, ∃ B v : M,
    Book J U ∧
    Lines L (Env.edit p d) (atomAt L raw U d b) (limit d) (ceiling d) B v d ∧
    ∀ c tag args, lt tag (num 7) → Wire.Occurs d c (pair tag args) →
      Checked (singleton c (pair tag args)) c →
      RateCost L p (limit d) (S (peak d)) d B v (stages d) c

theorem write (C : Chain T h H l X) (p : Env.Finite P b)
    (E : Rows P raw) (A : Look P raw) (ok : Checked d q)
    (high : lt (add d (num 323)) H) : WrittenLogic C.series p E A d := by
  have width := height ok high
  have bound : lt (spanSize (S (limit d))) H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (zero_lt_succ _)) width
  obtain ⟨J,a⟩ := Relative.Stages.produce C p E A bound
  obtain ⟨U,book⟩ := LTF.TOP3.Command.Age.Matrix.book a
  obtain ⟨B,v,lines⟩ := Book.write p book width
  exact ⟨J,U,B,v,book,lines,fun c tag args small hit checked =>
    logicalPaid (C := C) book lines width small hit checked⟩

def Ready (L : Series T h H l) (d : M) :=
  ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ g : Graded P raw rank s,
      WrittenLogic L (Heredity.Expiry.finite g p)
        (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) d

theorem prepare (C : Chain T h H l X) (ok : Checked d q)
    (positive : lt (num 0) h) (high : lt (add d (num 323)) H) :
    Ready C.series d := by
  obtain ⟨b,P,raw,rank,p,g⟩ := Heredity.LayerCode.build T positive s
  exact ⟨b,P,raw,rank,p,g,write C (Heredity.Expiry.finite g p)
    (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) ok high⟩

variable {reading : I.Lines.Reading} {ρ : Fin 6 → M}

theorem originalLocal (ctx : SatCtx ρ (H6.Time.localCtx reading.plan)) :
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = ρ 1 ∧ η 32 = ρ 2 ∧ lt (ρ 2) (η 27) ∧
        Synced (actual η ok) (S (η 21)) (η 27) (S (ρ 2)) (η 29) (η 20) := by
  have trial : Proof (H6.Time.localCtx reading.plan) I.Trial.atTriple.lift :=
    (H6.Time.finalAt reading.plan).snd.fst.fst
  have h := soundCtx trial ρ ctx
  change sat ρ D.Internal.Supply.trial5.lift at h
  rw [Form.lift,sat_sub,D.Internal.Supply.trial5,sat_sub,
    D.Internal.Supply.trial4,sat_sub,D.Internal.Supply.trial3,
    D.Internal.Supply.pad,sat_sub,D.Internal.Supply.trial] at h
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 D.Internal.Supply.slots.checked _ h
  have count : η 32 = ρ 2 := e 1
  refine ⟨η,ok,e 0,count,?_⟩
  rw [← count]
  exact LTF.TOP3.Command.checked η ok

theorem countLocal (ctx : SatCtx ρ (H6.Time.localCtx reading.plan)) :
    ρ 2 = add (add (ρ 3) (num 323)) (add (ρ 5) (ρ 4)) := by
  have count : Proof (H6.Time.localCtx reading.plan) H6.Time.enough.lift.lift :=
    (H6.Time.finalAt reading.plan).fst
  exact soundCtx count ρ ctx

theorem sourceLocal (ctx : SatCtx ρ (H6.Time.localCtx reading.plan)) :
    ∃ q, High.Source (ρ 5) (ρ 4) q ∧ Checked (ρ 3) q := by
  let τ := High.args (ρ 5) (ρ 4) (ρ 3)
  have split : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) τ)) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  have accepted : sat ρ I.datum.accepted.lift.lift.lift :=
    ctx _ (.tail _ (.tail _ (.head _)))
  rw [split,sat_lift,sat_lift,sat_lift] at accepted
  exact (High.accepted_iff ..).mp accepted

/-- The original local list has slots z,trial,count,d,a,b. -/
def PreparedAt (ρ : Fin 6 → M) :=
  ∃ q, High.Source (ρ 5) (ρ 4) q ∧ Checked (ρ 3) q ∧
    ∃ η : Fin 33 → M, ∃ ok : sat η D.Internal.Supply.slots.checked,
      η 31 = ρ 1 ∧ η 32 = ρ 2 ∧
      ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S (ρ 2)) (η 29) (η 20),
        lt (num 1) (S (η 21)) ∧
        le (add (ρ 3) (num 323)) (S (ρ 2)) ∧
        lt (add (ρ 3) (num 323)) (η 27) ∧ Ready c.toChain.series (ρ 3)

theorem fromLocal (ctx : SatCtx ρ (H6.Time.localCtx reading.plan)) : PreparedAt ρ := by
  obtain ⟨q,source,tape⟩ := sourceLocal ctx
  obtain ⟨η,ok,trial,count,high,c⟩ := originalLocal ctx
  have equation := countLocal ctx
  have bound : le (add (ρ 3) (num 323)) (ρ 2) := by
    rw [equation]
    exact le_add_right ..
  have height := lt_of_le_of_lt bound high
  exact ⟨q,source,tape,η,ok,trial,count,c,baseHigh η ok,
    le_of_lt (lt_succ.mpr bound),height,prepare c.toChain tape (zero_lt_succ _) height⟩

theorem fromPieces (t : M) (ctx : SatCtx (ext t ρ) H6.Pieces.ctx) : PreparedAt ρ := by
  have loc : SatCtx ρ (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp (fun _ h => ctx _ (.tail _ (.tail _ h)))
  exact fromLocal loc

#print axioms reserveHeight
#print axioms fromLocal
#print axioms fromPieces
end LTF.RULES.MatrixInput
