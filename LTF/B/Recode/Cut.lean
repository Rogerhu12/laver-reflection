import LTF.B.Recode.Branches
import LTF.A.Henkin

/-! A first-order cut principle for the three certificate formats. The
object-language antecedents are local to a single scan, a single Horn
rule, the record projection and MP. They do not quantify over RFN. -/
namespace LTF.B.Recode
open Laver.Arith (Term Form PA)
open LTF.A.Model
open Internal
variable {M : Type} [Ops M] {n w : Nat}

def holds (p : Form 1) (x : M) := sat (fun _ => x) p

def plug (p : Form 1) (x : Term n) : Form n := p.sub (fun _ => x)

theorem satPlug (ρ : Fin n → M) (p : Form 1) (x : Term n) :
    sat ρ (plug p x) ↔ holds p (val ρ x) := sat_sub ρ (fun _ => x) p

theorem definableHolds (p : Form 1) : Definable (holds (M := M) p) := by
  refine ⟨[],fun ρ _ => ⟨plug p (.var (A.Model.slot (0 : Fin 1))),?_⟩⟩
  intro v
  rw [satPlug,val,join_slot]

theorem allBlock (ρ : Fin n → M) (p : Form (n+w))
    (h : sat ρ (Internal.bind false n w p)) (v : Fin w → M) :
    sat (A.Model.join ρ v) p := by
  induction w with
  | zero => exact h
  | succ k ih => exact ih (.all p) h (fun i => v i.succ) (v 0)

def clauseAt (p : Form 1) (C : Clause) : Form 0 :=
  let s := slots 0 C.arity
  Internal.bind false 0 C.arity (.imp (plug p (C.lhs.sub s))
    (.imp (plug p (C.rhs.sub s)) (plug p (C.head.sub s))))

def localChecks (p : Form 1) : List Clause → Form 0
  | [] => plug p (.num 0)
  | c :: cs => .and (clauseAt p c) (localChecks p cs)

theorem readChecks (ρ : Fin 0 → M) (p : Form 1) (cs : List Clause)
    (h : sat ρ (localChecks p cs)) :
    holds p (num 0 : M) ∧ ∀ C ∈ cs, StableOn (holds (M := M) p) C := by
  induction cs with
  | nil =>
    exact ⟨(satPlug ρ p (.num 0)).mp h,fun _ h => by cases h⟩
  | cons c cs ih =>
    rw [localChecks,sat_and] at h
    obtain ⟨z,r⟩ := ih h.2
    refine ⟨z,?_⟩
    intro C hc
    rcases List.mem_cons.mp hc with e | hm
    · subst C
      intro σ
      have hlocal := h.1
      unfold clauseAt at hlocal
      have k := allBlock (w := c.arity) ρ _ hlocal σ
      simp only [sat,satPlug,val_sub,valSlots] at k
      exact k
    · exact r C hm

/-- Inputs are the exact raw verification relation, projection of a
verified record, and a binary inference on the target formula codes. -/
def baseStep (g : Form 1) : Form 0 :=
  .all (.all (.imp ((Raw.verify embedding).graph (pairT (.var 0) (.var 1)) (.num 1))
    (plug g (.var 1))))

def recordStep (p g : Form 1) : Form 0 :=
  .all (.all (.all (.all (.imp (plug p (nodeT 0 [.var 3,.var 2,.var 1,.var 0]))
    (plug g (.var 0))))))

def mpStep (g : Form 1) : Form 0 :=
  .all (.all (.imp (plug g (nodeT 3 [.var 1,.var 0]))
    (.imp (plug g (.var 1)) (plug g (.var 0)))))

theorem baseScan (ρ : Fin 0 → M) (g : Form 1) (h : sat ρ (baseStep g)) :
    Scan (holds (M := M) g) := by
  intro m σ d q he
  let r := ext (val σ d) (ext (val σ q) ρ)
  let test : Form 2 := (Raw.verify embedding).graph (pairT (.var 0) (.var 1)) (.num 1)
  have t : sat r test → sat r (plug g (.var 1)) := h (val σ q) (val σ d)
  let s : Laver.Arith.Sub 2 m := Fin.cases d (fun _ => q)
  have et : (fun j => val σ (s j)) = r := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => rfl
    | ⟨i+2,hi⟩ => omega
  apply (satPlug r g (.var 1)).mp
  apply t
  rw [← et]
  apply (sat_sub σ s test).mp
  unfold test
  rw [Raw.A.sub_graph,sub_pairT]
  exact he

/-- All four local hypotheses are inside the PA sentence, including
closure for each of the fixed rules. -/
theorem certificateCut (p g : Form 1) :
    PA (.imp (localChecks p Replay.fixedRules) (.imp (recordStep p g)
      (.imp (baseStep g) (.imp (mpStep g)
        (.all (.all (.imp B.prfTE (plug g (.var 1))))))))) := by
  apply completeness
  intro D _ _ hc hr hs hm q d h
  obtain ⟨z,ok⟩ := readChecks (M := D) Fin.elim0 p Replay.fixedRules hc
  have read : Reads (holds (M := D) p) (holds g) := by
    intro t w l a ha
    have hh := hr t w l a
    rw [sat,satPlug,satPlug] at hh
    exact hh ha
  have mp : Modus (holds (M := D) g) := by
    intro a b
    have hh := hm a b
    rw [sat,satPlug,sat,satPlug,satPlug] at hh
    exact hh
  let ρ := ext d (ext q (M := D) Fin.elim0)
  exact (satPlug ρ g (.var 1)).mpr (fromPrfAt (definableHolds p) z ok read
    (baseScan Fin.elim0 g hs) mp ρ (.var 0) (.var 1) h)

end LTF.B.Recode
