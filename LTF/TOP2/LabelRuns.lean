import LTF.TOP2.LabelWitness
import LTF.TOP2.LanguageHistory
import LTF.TOP2.RecordFailure
import LTF.LW.Anchor

/-!
# Two observations in the original trial

The source and its equality history are fixed before choosing any
bounds. The old relation is read at a candidate z from the witness
graph. This z may depend on Y and need not be the packed source.

On the original selected line the two geometric bottom cells are
legal at k = 165. This is an observation of the stored payload at
that time. It does not assert the separate late guard for the copy.
-/
namespace LTF.TOP2.LabelRuns
open Laver.Arith LTF.A.Model
open LTF.E.FGConsumer (Names Query env3)
open LTF.E.Coded.PAQuery (input short descriptor stop openTrial8)
open LTF.D.Internal.Supply (trial5 slots Fields)
open LTF.F.Bounded (Stable)
open LTF.L1.Rows (edge)
open LTF.TOP2.Interface (rawTableMatrices RawTableSeparation)
open LTF.TOP2.RecordCuts (query)
open LTF.TOP2.LabelHistory (source register)
open LTF.TOP2.LabelWitness (Box First Matches value)
open LTF.TOP2.LabelMatrices (matrices)

variable {M R : Type} [Ops M] {T : F.Trials R} {c : F.Cond}
  {D : T.Tasks} {hp : T.live c}

section Clock
open LTF.E.Coded.PAQuery (trial_head sat_read sat_lookup sat_legal sat_range LegalM RangeM)
variable [IsPA M]

private theorem bottom {n : Nat} (σ : Fin n → M) (f : Fields n) (ok : sat σ f.checked)
    (k : M) (hi : le k (S (val σ f.count))) :
    let d := (E.Coded.unpacked f).map (val σ)
    LegalM d k (num 0) (num 0) ∧ RangeM d (num 0) (num 0) := by
  intro d
  have lo : le (num 1) (S (val σ f.count)) := by
    rw [numeral 0]
    exact succ_le_of_lt (zero_lt_succ _)
  obtain ⟨u,hu⟩ := trial_head σ f ok hi
  obtain ⟨v,hv⟩ := trial_head σ f ok lo
  simp only [Fields.checked,Fields.common,Fields.facts,sat_and] at ok
  have base := ok.1.2.2.2.1.2.1
  rw [sat_read] at base
  let w := f.w.left
  have left : ∃ t, d.left = pair (val σ w.p) t :=
    ⟨pair (val σ w.a) (pair (val σ w.b) (pair (val σ w.c)
      (pair (val σ w.d) (pair (val σ w.e) (pair (val σ w.f) (num 0)))))),rfl⟩
  exact ⟨⟨_,base,u,hu,.inl rfl,.inl rfl⟩,
    v,hv,val σ w.p,left,fun _ => .inl rfl,.inl rfl⟩

/-- Each use of the reader below can take this same time on the
checked eight-slot assignment. Only the fixed window is used. -/
theorem anchor (ρ : Fin 8 → M) (tr : sat ρ trial5.lift.lift.lift)
    (fit : sat ρ (L1.Clock.fit (.num 165))) :
    sat (short ρ (num 165) (num 0) (num 0)) E.Coded.restriction.scope := by
  obtain ⟨σ,ok,h,count⟩ := openTrial8 ρ tr
  have last : le (stop (num 165)) (S (ρ 4)) := le_of_not_lt fit
  have hi : le (num 165) (S (ρ 4)) :=
    le_trans (le_of_lt (lt_succ_self _)) (le_trans (le_add_right _ _)
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) last)))
  rw [count] at hi
  let τ := short ρ (num 165) (num 0) (num 0)
  change sat τ E.Coded.queryScope
  rw [E.Coded.queryScope,sat_and,sat_lookup (d := input σ) τ (.var 6) _ h,
    sat_and,sat_legal,sat_range]
  refine ⟨?_,bottom σ slots ok (num 165) hi⟩
  rw [E.Coded.window,sat_and]
  exact ⟨lt_irrefl (num 165 : M),fit⟩

end Clock

variable (N : Names D hp M)

/-- Both sign bits refer to the given name z and the same y and run. -/
def Aligned (g : Query M) (z y : M) (i : Bool) (w : R) :=
  ∀ j, (T.holds w ((N.tags g).read z N.zero y j) ↔ j = i) ∧
    (T.holds w ((N.tags g).body (N.h N.zero) y j) ↔ j = i)

private theorem sign {n : Nat} (f : F.Signs.Raw n) (σ : Fin n → M) (i : Bool)
    (v : N.diagram.sat f σ ↔ i = true) (j : Bool) :
    N.diagram.mark f σ j ↔ j = i := by
  cases j with
  | true => exact v.trans (by cases i <;> simp)
  | false =>
    have no : N.diagram.mark f σ false ↔ ¬ N.diagram.sat f σ :=
      ⟨fun h a => N.diagram.clash (N.diagram.oppose a) h,
       (N.diagram.total f σ).resolve_left⟩
    exact no.trans ((not_congr v).trans (by cases i <;> simp))

private theorem aligned (g : Query M) (z y : M)
    (eq : N.mem y z ↔ N.diagram.sat g.expr (g.args (N.h N.zero) y)) :
    ∃ i : Bool, (N.mem y z ↔ i = true) ∧ Stable (D.run c hp) (Aligned N g z y i) := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, N.mem y z ↔ i = true := by
    by_cases h : N.mem y z
    · exact ⟨true,iff_of_true h rfl⟩
    · exact ⟨false,iff_of_false h (by decide)⟩
  obtain ⟨l,rd⟩ := RecordSigns.settles N N.atom3 (env3 z N.zero y)
  obtain ⟨m,bd⟩ := RecordSigns.settles N g.expr (g.args (N.h N.zero) y)
  refine ⟨i,hi,max l m,?_⟩
  intro n hn w run j
  have a := rd n (Nat.le_trans (Nat.le_max_left _ _) hn) w run j
  have b := bd n (Nat.le_trans (Nat.le_max_right _ _) hn) w run j
  exact ⟨a.trans (sign N _ _ i ((N.atom_iff z N.zero y).trans hi) j),
    b.trans (sign N _ _ i (eq.symm.trans hi) j)⟩

def Seen (ρ : Fin 8 → M) (d : M) (g : Query M) (t k y : M) :=
  sat (LabelPA.scene ρ (SourcePA.code id g) (source d g) t k N.zero y)
    (LabelPA.read E.Coded.restriction.read LabelPA.operation)

/-- The source is registered by the old equality test. The only change
of address on the read side is the graph s in Box.relayed. -/
def Joint (a : I.Levels) (ρ : Fin 8 → M) (k : M) :=
  ∃ d : M, (∀ g : Query M, sat (ext (source d g) (ext (SourcePA.code id g) ρ))
    (LabelPA.name E.Coded.record)) ∧
    ∀ Q Y : M, Cutoff.Large (fun B => ∃ s v t u,
      Box N.mem (value (matrices N a) ρ) Q (S N.zero) Y B s v t u ∧
      ∀ p ∈ rawTableMatrices, ∀ (θ : Nat → M) (b : M),
        let g := query N p θ b
        let q := SourcePA.code id g
        lt q Q → ∃ z, lt z B ∧ mark s q z ∧ First N.mem (value (matrices N a) ρ) Y q z ∧
          ∀ y, lt y Y → ∃ i : Bool,
            (Seen N ρ d g t k y ↔ i = true) ∧ (Seen N ρ d g u k y ↔ i = true) ∧
            Stable (D.run c hp) (fun w =>
              T.holds w ((register N d).history g (source d g)) ∧
              T.holds w (N.link N.zero (N.h N.zero)) ∧ Aligned N g z y i w))

variable [IsPA M] (a : I.Levels) (ρ : Fin 8 → M)
  (rows : G.Rows N.mem) (real : N.mem = edge a ρ)

include rows real in
private theorem correct (p : B.Fm) (listed : p ∈ rawTableMatrices)
    (θ : Nat → M) (b y : M) :
    let g := query N p θ b
    value (matrices N a) ρ (SourcePA.code id g) y ↔
      N.diagram.sat g.expr (g.args (N.h N.zero) y) :=
  (LabelMatrices.sat_matrices N a ρ rows real p listed θ b (num 0) y).trans
    (RecordCuts.query_iff N rows p θ b (N.h N.zero) y).symm

include rows real in
theorem observe (tr : sat ρ trial5.lift.lift.lift)
    (k : M) (hk : sat (short ρ k (num 0) (num 0)) E.Coded.restriction.scope) :
    Joint N a ρ k := by
  obtain ⟨σ,_,trial,_⟩ := openTrial8 ρ tr
  let d := descriptor (input σ)
  have stored (g : Query M) :
      sat (ext (source d g) (ext (SourcePA.code id g) ρ)) (LabelPA.name E.Coded.record) :=
    (LabelPA.fixed ρ trial _ _).mpr rfl
  refine ⟨d,stored,fun Q Y => ?_⟩
  apply (LabelWitness.boxes N a ρ rows real Q Y).map
  rintro B ⟨s,v,t,u,H⟩
  refine ⟨s,v,t,u,H,?_⟩
  intro p listed θ b g q hq
  obtain ⟨z,hz,pick,chart⟩ := H.picks q hq
  refine ⟨z,hz,(chart z hz).mpr rfl,pick,?_⟩
  intro y hy
  obtain ⟨i,hi,holds⟩ := aligned N g z y
    ((pick.1 y hy).trans (correct N a ρ rows real p listed θ b y))
  have read := (H.read hq (lt_succ_self N.zero) hy hz chart).trans hi
  have atBit (table : M) : Seen N ρ d g table k y ↔ bit table (pair q (pair N.zero y)) :=
    LabelPA.bitAt ρ tr q _ table k N.zero y (stored g) hk
  refine ⟨i,(atBit t).trans read,
    (atBit u).trans ((H.agree q N.zero y).symm.trans read),?_⟩
  have reg := D.stable ((LabelHistory.picked N rows d g (source d g)).mpr rfl)
  exact F.Bounded.joint reg (F.Bounded.joint (D.stable (N.linked N.zero)) holds)

include rows real in
/-- The anchor is available from the actual selected context, without
an additional timing or history premise. -/
theorem selected (ctx : SatCtx ρ Endpoint.r.selected) : Joint N a ρ (num 165) := by
  have tr := soundCtx (G.UnitPA.Coded.selected_trial Endpoint.r) ρ ctx
  exact observe N a ρ rows real tr _ (anchor ρ tr (soundCtx LW.baseTime ρ ctx))

private theorem disagree {g : Query M} {z y : M} {i j : Bool}
    (hit : RecordSigns.Conflict N g z y i j) :
    ¬ (N.mem y z ↔ N.diagram.sat g.expr (g.args (N.h N.zero) y)) := by
  intro eq
  obtain ⟨s,_,k,ok⟩ := aligned N g z y eq
  obtain ⟨ne,m,late⟩ := hit
  obtain ⟨w,run⟩ := D.many c hp (max k m)
  have seen := ok _ (Nat.le_max_left k m) w run
  obtain ⟨_,rd,bd⟩ := late _ (Nat.le_max_right k m) w run
  exact ne (((seen i).1.mp rd).trans ((seen j).2.mp bd).symm)

include rows in
private theorem empty {w : M} (good : G.W N.mem w) : ∃ e, G.EmptyAt N.mem e := by
  have slice : G.Slice N.mem (fun _ => True) :=
    fun b => ⟨b,fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩⟩
  obtain ⟨e,_,low⟩ := rows.minimum slice good trivial
  exact ⟨e,fun x h => low x h trivial⟩

include rows real in
/-- One failed matrix fixes a single query, independently of Y. Some
name realizes each bounded comparison and every disagreement with
such a name occurs beyond the box. Each fixed name bound B eventually
fails. With a well-founded name the requested positive outputs must
also be cofinal in the PA order. -/
theorem failure (bad : ¬ RawTableSeparation N.mem) :
    ∃ p ∈ rawTableMatrices, ∃ (θ : Nat → M) (b : M),
      let g := query N p θ b
      let q := SourcePA.code id g
      let P := value (matrices N a) ρ
      (∀ Y, (∃ z, First N.mem P Y q z) ∧
        ∀ z, Matches N.mem P Y q z →
          ∃ y i j, le Y y ∧ RecordSigns.Conflict N g z y i j) ∧
      (∀ B, Cutoff.Large (fun Y => ∀ z, lt z B → ¬ Matches N.mem P Y q z)) ∧
      (∀ w, G.W N.mem w → ∀ Y, ∃ y, le Y y ∧ N.mem y b ∧
        B.Fm.Holds N.mem (B.Fm.setAt θ 0 y) p) := by
  obtain ⟨p,hp',θ,b,fail⟩ := RecordSigns.conflictOfFailure N rows bad
  let g := query N p θ b
  let q := SourcePA.code id g
  let P := value (matrices N a) ρ
  have dr : Definable₂ N.mem := by
    rw [real]
    exact LabelProfiles.binary a.edge ρ
  have dP : Definable₂ P := LabelWitness.valueDef _ _
  have wrong {z y : M} {i j : Bool} (h : RecordSigns.Conflict N g z y i j) :
      ¬ (N.mem y z ↔ P q y) :=
    fun right => disagree N h (right.trans (correct N a ρ rows real p hp' θ b y))
  have none : ¬ G.Row N.mem (P q) := by
    rintro ⟨z,h⟩
    obtain ⟨y,i,j,hit⟩ := fail z
    exact wrong hit (h y)
  refine ⟨p,hp',θ,b,?_,LabelWitness.escape dr dP q none,?_⟩
  · intro Y
    refine ⟨LabelWitness.first dr dP rows Y q,?_⟩
    intro z check
    obtain ⟨y,i,j,hit⟩ := fail z
    exact ⟨y,i,j,le_of_not_lt (fun h => wrong hit (check y h)),hit⟩
  · intro w good Y
    obtain ⟨e,he⟩ := empty N rows good
    apply Classical.byContradiction
    intro no
    apply none
    apply LabelWitness.bounded dr dP rows he q Y
    intro y yes
    exact Classical.byContradiction fun miss => no ⟨y,le_of_not_lt miss,
      (LabelMatrices.sat_matrices N a ρ rows real p hp' θ b (num 0) y).mp yes⟩

#print axioms anchor
#print axioms observe
#print axioms selected
#print axioms failure
end LTF.TOP2.LabelRuns
