import LTF.H6.Time
import LTF.B.Classify

/-!
# Lower consumer of the tape-dependent trial budget

The count changes the final selection only.  The all-prefix cover,
the trial predicate, the grouped observations, the check of B and the
three block sequents keep their original types.  The counter assumption
is confined to Finite.uniform.  Neither the datum nor its hit predicate
depends on the selection rule.
-/
namespace LTF.H6.Time
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal
open LTF.F.Joint
open LTF.F.Joint.Decode
open LTF.I.Lines (Reading interpreted valid table active)

set_option maxRecDepth 4096

section Group

variable {M : Type} [Ops M] [IsPA M]

/-- The same prefix covers all name groups and the matrix group.
The strict inequality allows padding without changing any group index. -/
theorem longEnough (p : I.Plan) (ρ : Fin 6 → M) (ctx : SatCtx ρ (localCtx p)) :
    lt (add (ρ 5) (ρ 4)) (ρ 2) := by
  have k : ρ 2 = add (add (ρ 3) (num 323)) (add (ρ 5) (ρ 4)) :=
    soundCtx (finalAt p).fst ρ ctx
  rw [k]
  apply lt_add_of_pos_left
  refine lt_of_lt_of_le ?_ (le_add_left (ρ 3) (num 323))
  rw [numeral 322]
  exact zero_lt_succ _

theorem histories (test : Form 8) (ρ : Fin 6 → M) (u : M)
    (hu : Loaded (groups test) ρ u) (len : lt (add (ρ 5) (ρ 4)) (ρ 2)) :
    sat ρ (Packet.histories digit del) := by
  apply (historiesAt ρ).mpr
  intro t m hb
  have zeroBound : lt (num 0) (ρ 2) := lt_of_le_of_lt (zero_le _) len
  obtain ⟨c,l,hw,ha,hc⟩ := (groupAt test ρ u _ hu zeroBound t m hb).1 rfl
  refine ⟨c,l,hw,ha,hc,?_⟩
  intro j x hx
  have hj : le j (ρ 4) := by
    obtain ⟨_,_,d⟩ := hx
    exact lt_succ.mp d.1
  have hji : lt j (ρ 2) := lt_of_le_of_lt (le_trans hj (le_add_left _ _)) len
  exact (groupAt test ρ u j hu hji t m hb).2.1 c hw x hx

theorem labels (test : Form 8) (ρ : Fin 6 → M) (u : M)
    (hu : Loaded (groups test) ρ u) (len : lt (add (ρ 5) (ρ 4)) (ρ 2)) :
    sat ρ (Packet.labels digit qualifies) := by
  simp only [Packet.labels, sat, getAt, qualifies_iff, val]
  intro s rest t m _ hb j v hj hv
  have eq : ρ 5 = pair t m := hb
  have hjt : lt j t := hj
  have ht : lt t (ρ 5) := by rw [eq]; exact fst_lt_pair _ _
  have hji : lt j (ρ 2) :=
    lt_trans (lt_trans hjt ht) (lt_of_le_of_lt (le_add_right _ _) len)
  exact (groupAt test ρ u j hu hji t m eq).2.2 hjt v hv

/-- Recover every observation under the extended local context. The
successful sign is obtained by the original block transfer at the
same u,t,m.  A single mask pair and a single list serve all readings. -/
theorem observe (item : Form 5) (extra : Form 8) (D : Block.Data) (satF : Form 7)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    Proof (interpreted satF :: localCtx (groupPlan item (linked extra D))) observations := by
  apply I.consequence
  intro N _ _ ρ ctx
  let p := groupPlan item (linked extra D)
  have c : SatCtx ρ (localCtx p) := pop ctx
  have len := longEnough p ρ c
  have pos := lt_of_le_of_lt (zero_le _) len
  have ok : sat ρ (Valuation.numeric (groups (linked extra D))) := c _ (.head _)
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,loaded⟩ := ok
  have hist := histories (linked extra D) ρ u loaded len
  have lab := labels (linked extra D) ρ u loaded len
  obtain ⟨B,p₀,v,t,m,mask,b,hc,hz,seen,checked⟩ := profile (linked extra D) ρ u loaded pos
  have compatible := linkAt extra D ρ u t m loaded pos b
  have interp : sat ρ (interpreted satF) := ctx _ (.head _)
  have accepted : sat ρ I.datum.accepted.lift.lift.lift := c _ (.tail _ (.tail _ (.head _)))
  have h : SatCtx (ext m (ext t (ext u ρ))) (semanticCtx satF) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · rw [sat_lift, sat_lift, sat_lift]
          exact accepted
      · rw [sat_lift, sat_lift, sat_lift]
        exact interp
    · exact b
  have yes := bitAt ρ u t m B p₀ v mask
    (soundCtx (stamped D satF beginning one endAt) _ (h.cons compatible))
  rw [observations,Packet.reads,sat_and,sat_and]
  refine ⟨?_,hist,lab⟩
  simp only [Cells.evidence, sat_ex, sat_and, signAt, sat, Paths.get, sat_sub,
    tableAt, val]
  exact ⟨B,p₀,v,t,m,b,hc,hz,seen,yes,checked⟩

/-- Recover the data accepted by the outer hit predicate from the
same realization and assignment. -/
theorem decodeTrial (item : Form 5) (extra : Form 8) (D : Block.Data) (satF : Form 7)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    Proof (interpreted satF :: localCtx (groupPlan item (linked extra D)))
      (Finite.data I.datum) := by
  let p := groupPlan item (linked extra D)
  have obs := observe item extra D satF beginning one endAt
  have check : Proof (localCtx p) I.datum.trial.lift := (finalAt p).snd.fst.fst
  apply I.consequence
  intro N _ _ ρ ctx
  have withTrial : SatCtx ρ [I.datum.trial.lift] :=
    SatCtx.cons (fun _ h => (List.not_mem_nil h).elim) (soundCtx check ρ (pop ctx))
  exact soundCtx readSame ρ (withTrial.cons (soundCtx obs ρ ctx))

end Group

/- The last-line calculation of I.Lines is private and specializes the
old context. Here the same replay has an arbitrary arithmetic context
with an explicit projection to the accepted original proof. -/
section Replay
open LTF.I
open LTF.I.Lines
variable {M : Type} [Ops M]

private theorem unlift (D : Triple) (ρ : Fin 6 → M)
    (a : sat ρ D.accepted.lift.lift.lift) :
    sat (fun i : Fin 3 => ρ i.succ.succ.succ) D.checked := by
  simp only [Form.lift, sat_sub, Triple.accepted, sat_and] at a
  exact a.2

/-- Keep the checked formulas abstract while opening their binders.
The last four equalities are supplied by reduction at the call site. -/
private theorem replay (D : Triple) (K : A.Outer.Backend) (predicate : Form 8)
    (checker : Form 2) (truth good : Form 7) (goal : Form 6) (ρ : Fin 6 → M) [IsPA M]
    (hd : D.checked = A.Outer.checked K (.var 2) (.var 1) (.var 0))
    (hk : K.prfTE = checker)
    (hg : good = .imp suffix (.all (.imp predicate (skip truth))))
    (he : goal = .ex (.ex (.and (A.Outer.instanceGraph (.var 7) (.var 6) (.var 1))
      (.and (A.Outer.bin K.translate (.var 1) (.var 0)) (skip truth)))))
    (hp : ∀ e : Fin 8 → M, sat e predicate ↔
      sat (ext (val e (.var 1)) (ext (val e (.var 0)) Fin.elim0)) checker)
    (h : sat ρ (.all good)) (a : sat ρ D.accepted.lift.lift.lift) :
    sat ρ goal := by
  have acc := unlift D ρ a
  rw [hd] at acc
  rw [hg] at h
  rw [he]
  simp only [A.Outer.checked, hk, sat_ex, sat_and, A.Outer.instanceGraph, ternary,
    binary, val_lift, val, sat_skip] at acc ⊢
  obtain ⟨u,q,inst,tr,chk⟩ := acc
  have same : sat (ext (ρ 3) ρ) suffix := by
    rw [suffix, sat_ex]
    exact ⟨num 0, (sat_suffix ..).mpr (drops_start _)⟩
  exact ⟨u,q,inst,tr,(sat_skip ρ (ρ 3) q truth).mp
    (h (ρ 3) same q ((hp (ext q (ext (ρ 3) ρ))).mpr chk))⟩

private theorem last (truth : Form 7) (ρ : Fin 6 → M) [IsPA M]
    (h : sat ρ (.all (valid truth)))
    (a : sat ρ datum.accepted.lift.lift.lift) :
    sat ρ (interpreted truth) :=
  replay datum fixedBackend (B.prfAt (.var 1) (.var 0)) B.prfTE truth
    (valid truth) (interpreted truth) ρ rfl rfl rfl rfl
    (fun e => prf e (.var 1) (.var 0)) h a

theorem concludeAt {Γ : Context 6} {truth : Form 7}
    (acc : Proof Γ I.datum.accepted.lift.lift.lift)
    (h : Proof Γ (.all (Code.below (valid truth)))) : Proof Γ (interpreted truth) := by
  apply I.consequence
  intro M _ _ ρ g
  exact last truth ρ (soundCtx (all_valid h) ρ g) (soundCtx acc ρ g)
end Replay

theorem instanceE (r : Reading) (top : Proof (selected r) (r.level.inst Reading.height))
    (down : Proof (selected r) (G.Derivation.backward r.level))
    (bottom : Proof (selected r) (.imp (r.level.inst (.num 0)) (valid r.truth).lift)) :
    Proof (context r) (.imp (table r.truth).instanceE (valid r.truth)) := by
  have atZero := G.Derivation.descend r.level Reading.height down top
  have applied : Proof (selected r) (valid r.truth).lift := Proof.mp bottom atZero
  have single : Proof (active :: (context r))
      (.imp (I.Instruction.scheme (.var 0)) (valid r.truth)) := by
    apply Proof.intro
    apply Proof.exE (.here _ _)
    apply applied.weak
    intro f hf
    rcases List.mem_cons.mp hf with eq|mem
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (.tail _ mem)
  have input := Proof.here (table r.truth).instanceE (context r)
  exact .intro ((((Proof.intro single).more _).mp input.fst).mp input.snd)

/-- All five cases of the actual line checker, with the prior quantified
over all internally smaller suffixes. -/
theorem interpret (r : Reading)
    (logic : Proof (context r) (.imp (table r.truth).logic (valid r.truth)))
    (zf : Proof (context r) (.imp (table r.truth).zf (valid r.truth)))
    (top : Proof (selected r) (r.level.inst Reading.height))
    (down : Proof (selected r) (G.Derivation.backward r.level))
    (bottom : Proof (selected r) (.imp (r.level.inst (.num 0)) (valid r.truth).lift))
    (mp : Proof (context r) (.imp (table r.truth).mp (valid r.truth)))
    (gen : Proof (context r) (.imp (table r.truth).gen (valid r.truth))) :
    Proof (localCtx r.plan) (interpreted r.truth) := by
  have deriv : (table r.truth).Local (localCtx r.plan) :=
    ⟨I.Lines.base _ _,I.Lines.dispatch _ _ B.classify,logic,zf,
      instanceE r top down bottom,mp,gen,I.Lines.append _ _⟩
  exact concludeAt (.hyp (.tail _ (.tail _ (.head _)))) ((table r.truth).allLines deriv)

/-- PA recovers the actual finite witness sentence before invoking D.
Changing the length costs no new premise on stage coverage. -/
theorem finite (item : Form 5) (extra : Form 8) (D : Block.Data) (satF : Form 7)
    (cover : Proof I.Schedule.bad
      (.all (.ex (groupPlan item (linked extra D)).schedule.batch.cover)))
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D))
    (interp : Proof (localCtx (groupPlan item (linked extra D))) (interpreted satF)) :
    PA (Finite.statement I.datum) := by
  let p := groupPlan item (linked extra D)
  have read := (Proof.intro (decodeTrial item extra D satF beginning one endAt)).mp interp
  exact Finite.uniform I.datum (diagram p) LTF.H6.Time.length cover (LTF.H6.Time.readList p) read

/-- The same implementation-side lower implication, disposing the
trial-length choice inside the derivation. -/
theorem lower (item : Form 5) (extra : Form 8) (D : Block.Data) (satF : Form 7)
    (levelF : Form 9) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex (reading item (linked extra D) satF levelF).plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D))
    (logic : Proof (context (reading item (linked extra D) satF levelF)) (.imp (table satF).logic (valid satF)))
    (zf : Proof (context (reading item (linked extra D) satF levelF)) (.imp (table satF).zf (valid satF)))
    (top : Proof (selected (reading item (linked extra D) satF levelF)) (levelF.inst Reading.height))
    (down : Proof (selected (reading item (linked extra D) satF levelF)) (G.Derivation.backward levelF))
    (bottom : Proof (selected (reading item (linked extra D) satF levelF)) (.imp (levelF.inst (.num 0)) (valid satF).lift))
    (mp : Proof (context (reading item (linked extra D) satF levelF)) (.imp (table satF).mp (valid satF)))
    (gen : Proof (context (reading item (linked extra D) satF levelF)) (.imp (table satF).gen (valid satF))) :
    PA (.imp ltSentence I.reflection) :=
  useLength d (finite item extra D satF cover beginning one endAt
    (interpret (reading item (linked extra D) satF levelF) logic zf top down bottom mp gen))

#print axioms observe
#print axioms decodeTrial
#print axioms interpret
#print axioms finite
#print axioms lower
end LTF.H6.Time
