import LTF.TOP2.LanguageLabelPA
import LTF.G.UnitRaw
import LTF.G.UnitCells

/-!
# New test rows on the same coded trial

A positive label stores the cell, the old E descriptor and one
parameter code. Its marker is the first path value. The new branch
is enabled only outside the copy domain and only with a valid
descriptor. The truth branch, the copy graph and every old row keep
their original readings.

The output theorem is at the extended edge. An intersection with
that output on the copy domain needs the cut law at this edge.
-/
namespace LTF.TOP2.Extension
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (Data numeric positive positive_spec not_numeric positive_unique first unique_first)
open LTF.G.UnitPA.Coded (data levels path truthTag reading visit cellBelow sat_cell)
open LTF.E.Coded.PAQuery (descriptor)
open LTF.L1.Rows (un atUn)

variable {M : Type} [Ops M]

def slots (ρ : Fin 8 → M) (t y x k z : M) : Fin 13 → M :=
  ext t (ext y (ext x (ext k (ext z ρ))))

/-- After binding cell, query and source, the ambient eight slots
start at 8. The record name is slot 7 and the right input slot 4. -/
private def nameArgs : Laver.Arith.Sub 10 16 :=
  Fin.cases (.var 0) (Fin.cases (.var 1) (fun i => .var (param 8 i)))

private def testArgs : Laver.Arith.Sub 11 16 :=
  Fin.cases (.var 4) (Fin.cases (.num 0)
    (Fin.cases (.var 1) (fun i => .var (param 8 i))))

def payload (T : Form 11) : Form 13 :=
  .ex (.ex (.ex (.and (.eq (.var 7) (G.UnitPA.pack (.var 2) (.var 0)))
    (.and ((LabelPA.name E.Coded.record).sub nameArgs) (T.sub testArgs)))))

private theorem sat_nameArgs (ρ : Fin 8 → M) (t y x k z c q s : M) (A : Form 10) :
    sat (ext s (ext q (ext c (slots ρ t y x k z)))) (A.sub nameArgs) ↔
      sat (ext s (ext q ρ)) A := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ A)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j <;> rfl

private theorem sat_testArgs (ρ : Fin 8 → M) (t y x k z c q s : M) (T : Form 11) :
    sat (ext s (ext q (ext c (slots ρ t y x k z)))) (T.sub testArgs) ↔
      sat (ext y (ext (num 0) (ext q ρ))) T := by
  rw [sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ T)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun l => ?_) j
  · rfl
  refine Fin.cases ?_ (fun h => ?_) l <;> rfl

private theorem sat_payload (ρ : Fin 8 → M) (t y x k z : M) (T : Form 11) :
    sat (slots ρ t y x k z) (payload T) ↔
      ∃ c q s, z = pair c s ∧ sat (ext s (ext q ρ)) (LabelPA.name E.Coded.record) ∧
        sat (ext y (ext (num 0) (ext q ρ))) T := by
  rw [payload,sat_ex]
  apply exists_congr
  intro c
  rw [sat_ex]
  apply exists_congr
  intro q
  rw [sat_ex]
  apply exists_congr
  intro s
  rw [sat_and,sat_and,sat_nameArgs,sat_testArgs] <;> rfl

def Reserved (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (z : M) :=
  ¬ sat (ext z ρ) (data f o).old ∧
    ∃ c q s, z = pair c s ∧ sat (ext s (ext q ρ)) (LabelPA.name E.Coded.record)

private def gate (f : Form 10) (o : Form 13) : Form 13 :=
  .and (.neg (un 5 (data f o).old 4)) (payload (.eq (.var 0) (.var 0)))

private theorem sat_gate (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (t y x k z : M) :
    sat (slots ρ t y x k z) (gate f o) ↔ Reserved f o ρ z := by
  rw [gate,sat_and,sat_payload]
  refine and_congr (not_congr (atUn 5 (slots ρ t y x k z) (data f o).old 4)) ?_
  constructor
  · rintro ⟨c,q,s,e,h,_⟩
    exact ⟨c,q,s,e,h⟩
  · rintro ⟨c,q,s,e,h⟩
    exact ⟨c,q,s,e,h,rfl⟩

/-- Fill the existing alternative-reader slot. No parameter is
added to the eight-variable context. -/
def extend (f : Form 10) (o : Form 13) (T : Form 11) : Form 13 :=
  .and (.imp (gate f o) (payload T)) (.imp (.neg (gate f o)) o)

variable (f : Form 10) (o : Form 13) (T : Form 11)

theorem copy (lower upper : Form 9) (sim : Form 10) :
    (levels f (extend f o T) lower upper sim).copy =
      (levels f o lower upper sim).copy := rfl

theorem original (ρ : Fin 8 → M) (t y x k z : M) (free : ¬ Reserved f o ρ z) :
    sat (slots ρ t y x k z) (extend f o T) ↔ sat (slots ρ t y x k z) o := by
  have off := mt (sat_gate f o ρ t y x k z).mp free
  rw [extend,sat_and]
  exact ⟨fun h => h.2 off,fun h => ⟨fun h' => (off h').elim,fun _ => h⟩⟩

theorem alternative (ρ : Fin 8 → M) (t y x k z : M) (admitted : Reserved f o ρ z) :
    sat (slots ρ t y x k z) (extend f o T) ↔ sat (slots ρ t y x k z) (payload T) := by
  have hit := (sat_gate f o ρ t y x k z).mpr admitted
  rw [extend,sat_and]
  exact ⟨fun h => h.1 hit,fun h => ⟨fun _ => h,fun n => (n hit).elim⟩⟩

theorem sat_reading (s : Form 13) (ρ : Fin 8 → M) (t y x k z : M) :
    sat (slots ρ t y x k z) (reading s) ↔
      (sat (ext z ρ) truthTag → sat (slots ρ t y x k z) visit) ∧
      (¬ sat (ext z ρ) truthTag → sat (slots ρ t y x k z) s) := by
  have tag : sat (slots ρ t y x k z) truthTag.lift.lift.lift.lift ↔
      sat (ext z ρ) truthTag := by
    rw [slots,sat_lift,sat_lift,sat_lift,sat_lift]
  rw [reading,sat_and]
  exact and_congr (imp_congr tag Iff.rfl) (imp_congr (not_congr tag) Iff.rfl)

def arrival (ρ : Fin 8 → M) (y z : M) :=
  let σ := ext y (ext (val ρ Data.zero) (ext (val ρ G.UnitPA.Coded.start) (ext z ρ)))
  val σ (I.Query.answerIndex (.var 2) (.num 8))

/-- Expose both branches at the answer time used by the raw edge. -/
theorem edgeAt (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) (data f o).edge ↔
      (¬ sat (ext y (ext z ρ)) numeric →
        sat (ext y (ext z ρ)) (data f o).range ∧
        sat (slots ρ (arrival ρ y z) y (val ρ Data.zero) (val ρ G.UnitPA.Coded.start) z)
          (reading o)) := by
  let d := data f o
  let σ := ext y (ext (val ρ Data.zero) (ext (val ρ d.start) (ext z ρ)))
  rw [Data.edge,sat,sat,d.apply_args]
  refine imp_congr Iff.rfl ?_
  rw [I.Query.read,sat_inst]
  change sat _ (.and d.query.inRange.lift d.visit) ↔ _
  rw [sat_and,sat_lift]
  refine and_congr ?_ Iff.rfl
  change sat σ (.and (.eq (.var 1) Data.zero.lift.lift.lift.lift)
    (F.Internal.skip (F.Internal.skip d.range))) ↔ _
  unfold σ
  rw [sat_and,sat,val_lift,val_lift,val_lift,val_lift,I.sat_skip,I.sat_skip]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem unreserved (ρ : Fin 8 → M) (y z : M) (free : ¬ Reserved f o ρ z) :
    sat (ext y (ext z ρ)) (data f (extend f o T)).edge ↔
      sat (ext y (ext z ρ)) (data f o).edge := by
  rw [edgeAt f (extend f o T),edgeAt f o]
  refine imp_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [sat_reading,sat_reading]
  exact and_congr Iff.rfl (imp_congr Iff.rfl (original f o T ρ _ _ _ _ z free))

theorem old (ρ : Fin 8 → M) (x z : M) (hz : sat (ext z ρ) (data f o).old) :
    sat (ext x (ext z ρ)) (data f (extend f o T)).edge ↔
      sat (ext x (ext z ρ)) (data f o).edge :=
  unreserved f o T ρ x z (fun h => h.1 hz)

theorem truth (ρ : Fin 8 → M) (x z : M) (tag : sat (ext z ρ) truthTag) :
    sat (ext x (ext z ρ)) (data f (extend f o T)).edge ↔
      sat (ext x (ext z ρ)) (data f o).edge := by
  rw [edgeAt f (extend f o T),edgeAt f o]
  refine imp_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [sat_reading,sat_reading]
  exact and_congr Iff.rfl ⟨fun _ n => (n tag).elim,fun _ n => (n tag).elim⟩

variable [IsPA M]

/-- Changing only the payload cannot move a label into the old
domain. This uses the actual seventh-coordinate test. -/
theorem sameCell (ρ : Fin 8 → M) (c v w : M) :
    sat (ext (pair c v) ρ) (data f o).old ↔
      sat (ext (pair c w) ρ) (data f o).old := by
  rw [(data f o).old_spec,(data f o).old_spec]
  apply exists_congr
  intro p
  refine and_congr Iff.rfl ?_
  exact (sat_cell (ext (pair c v) (ext p ρ)) (.var 0) (.var 1) c v rfl).trans
    (sat_cell (ext (pair c w) (ext p ρ)) (.var 0) (.var 1) c w rfl).symm

private theorem rangeAt (ρ : Fin 8 → M) (p tail w y : M)
    (hp : sat (ext p ρ) (first path)) :
    sat (ext y (ext (pair (pair p tail) w) ρ)) (data f o).range ↔
      sat (ext y ρ) (data f o).old := by
  let z := pair (pair p tail) w
  have pos : sat (ext p (ext z ρ)) positive :=
    (positive_spec ρ p z).mpr ⟨tail,w,rfl⟩
  rw [(data f o).range_spec,(data f o).old_spec]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain rfl := positive_unique ρ p i z pos hi
    exact ⟨_,hp,h⟩
  · rintro ⟨i,hi,h⟩
    obtain rfl := unique_first path ρ p i hp hi
    exact ⟨_,pos,h⟩

private theorem nontruth (ρ : Fin 8 → M) (u : E.Coded.Data M) (c q : M) :
    ¬ sat (ext (pair c (pair (descriptor u) q)) ρ) truthTag := by
  intro h
  rw [truthTag,sat_ex] at h
  obtain ⟨e,h⟩ := h
  obtain ⟨b,h⟩ := (sat_ex ..).mp h
  change pair c (pair (descriptor u) q) = pair e (pair (num 0) b) at h
  have eq := (pair_inj (pair_inj h).2).1
  have pos : lt (num 0) (descriptor u) := pair_pos _ _
  rw [eq] at pos
  exact lt_irrefl _ pos

theorem packedAt (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = E.Coded.PAQuery.pack u) (c q t y x k : M) :
    sat (slots ρ t y x k (pair c (pair (descriptor u) q))) (payload T) ↔
      sat (ext y (ext (num 0) (ext q ρ))) T := by
  rw [sat_payload]
  constructor
  · rintro ⟨b,a,s,eq,stored,h⟩
    have name := (LabelPA.fixed ρ trial a s).mp stored
    have same := (pair_inj ((pair_inj eq).2.trans name)).2
    exact same.symm ▸ h
  · exact fun h => ⟨c,q,pair (descriptor u) q,rfl,
      (LabelPA.fixed ρ trial q _).mpr rfl,h⟩

/-- The cell and descriptor are fixed for the whole family of tests.
The query code fixes the output before y is chosen. Its raw range is
the old copy domain, with no further restriction on the input. -/
theorem output (ρ : Fin 8 → M) {u : E.Coded.Data M}
    (trial : ρ 3 = E.Coded.PAQuery.pack u) (p tail : M)
    (hp : sat (ext p ρ) (first path))
    (fresh : ¬ sat (ext (pair (pair p tail) (num 0)) ρ) (data f o).old) (q y : M) :
    sat (ext y (ext (pair (pair p tail) (pair (descriptor u) q)) ρ))
      (data f (extend f o T)).edge ↔
      sat (ext y ρ) (data f o).old ∧ sat (ext y (ext (num 0) (ext q ρ))) T := by
  let c := pair p tail
  let s := pair (descriptor u) q
  let z := pair c s
  have pos : sat (ext p (ext z ρ)) positive :=
    (positive_spec ρ p z).mpr ⟨tail,s,rfl⟩
  have used : Reserved f o ρ z := by
    refine ⟨fun h => fresh ((sameCell f o ρ c s (num 0)).mp h),?_⟩
    exact ⟨c,q,s,rfl,(LabelPA.fixed ρ trial q s).mpr rfl⟩
  let t := arrival ρ y z
  let x := val ρ Data.zero
  let k := val ρ G.UnitPA.Coded.start
  have no := nontruth ρ u c q
  have branch : sat (slots ρ t y x k z) (reading (extend f o T)) ↔
      sat (slots ρ t y x k z) (extend f o T) := by
    rw [sat_reading]
    exact ⟨fun h => h.2 no,fun h => ⟨fun a => (no a).elim,fun _ => h⟩⟩
  have actual := branch.trans ((alternative f o T ρ t y x k z used).trans
    (packedAt T ρ trial c q t y x k))
  have answer := and_congr (rangeAt f o ρ p tail s y hp) actual
  rw [edgeAt f (extend f o T)]
  exact ⟨fun h => answer.mp (h (not_numeric ρ p y z pos)),fun h _ => answer.mpr h⟩

#print axioms copy
#print axioms old
#print axioms unreserved
#print axioms truth
#print axioms output
end LTF.TOP2.Extension
