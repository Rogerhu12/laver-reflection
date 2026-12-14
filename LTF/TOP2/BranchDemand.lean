import LTF.TOP2.BranchBound
import LTF.TOP2.BranchTrial

/-!
# A cutoff and an independent trial count

The arithmetic family has free slots k,u,ρ. Inside it the trial count K
is strictly larger than the reserve for k, the k decisions, two common
steps and a suffix of length k. A request for a longer suffix n is
met by selecting k above n. The observed addresses still stop at k.

The additional check Q sees r,K,k,u,ρ. It can inspect a whole record
of decisions at one point. The probe example below obtains all the
bits of any fixed observation together on one failed trial. It does
not infer the signed clauses from an unrestricted observation.
-/
namespace LTF.TOP2.Branch.Demand
open Laver.Arith LTF.A.Model
open LTF.B (Fm)
open LTF.H6.Names.Code (digit sat_digit)
open Trial (cover)
variable {M : Type} [Ops M] (ps : List Fm) (Q : Form 12) (ρ : Fin 8 → M)

def depth (k : M) := val (ext k ρ) (Raw.reserve (.var 0) ps)

def amount (k n : M) := add (depth ps ρ k) (add k (add (num 1) (add (num 1) n)))

def bound : Term 9 :=
  .add (Raw.reserve (.var 0) ps) (.add (.var 0) (.add (.num 1) (.add (.num 1) (.var 0))))

private def skip (t : Term 9) : Term 10 :=
  t.sub (Fin.cases (.var 0) (fun i => .var (param 2 i)))

private theorem atSkip (k u : M) (t : Term 9) :
    val (ext k (ext u ρ)) (skip t) = val (ext k ρ) t := by
  rw [skip,val_sub]
  apply congrArg (fun σ => val σ t)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private def guard : Form 12 :=
  cover.sub (Fin.cases (.var 0) (Fin.cases (.var 1) (fun i => .var (param 9 i))))

def point (k u K r : M) := ext r (ext K (ext k (ext u ρ)))

private theorem atGuard (k u K r : M) :
    sat (point ρ k u K r) guard ↔ Good cover ρ K r := by
  rw [guard,sat_sub,Good]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ cover)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

def family : Form 10 :=
  .ex (.ex (.and (.lt (skip (bound ps)).lift.lift (.var 1)) (.and guard Q)))

theorem atFamily (k u : M) :
    check (family ps Q) ρ k u ↔
      ∃ K r, lt (amount ps ρ k k) K ∧ Good cover ρ K r ∧ sat (point ρ k u K r) Q := by
  rw [check,family,sat_ex]
  apply exists_congr
  intro K
  rw [sat_ex]
  apply exists_congr
  intro r
  rw [sat_and,sat,val_lift,val_lift,atSkip,sat_and]
  exact and_congr Iff.rfl (and_congr (atGuard ρ k u K r) Iff.rfl)

variable (f : Form 12)

private def remove : Form 13 :=
  f.sub (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
    (Fin.cases (.var 3) (fun i => .var (param 5 i))))))

def probe : Form 12 :=
  .all (.imp (.lt (.var 0) (.var 3)) (.iff (digit (.var 4) (.var 0)) (remove f)))

def look (k K r i : M) := sat (ext i (ext r (ext K (ext k ρ)))) f

private theorem atRemove (k u K r i : M) :
    sat (ext i (point ρ k u K r)) (remove f) ↔ look ρ f k K r i := by
  rw [remove,sat_sub,look]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ f)
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · rfl
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  refine Fin.cases ?_ (fun c => ?_) b
  · rfl
  refine Fin.cases ?_ (fun e => ?_) c <;> rfl

theorem atProbe (k u K r : M) :
    sat (point ρ k u K r) (probe f) ↔
      ∀ i, lt i k → (bit u i ↔ look ρ f k K r i) := by
  simp only [probe,sat,sat_iff,sat_digit,atRemove]
  <;> rfl

variable [IsPA M]

theorem supply (bad : SatCtx (base ρ) I.Schedule.bad) (k n : M) :
    ∃ K r, lt (amount ps ρ k n) K ∧ Good cover ρ K r ∧
      sat (Trial.scene ρ K r) E.Coded.restriction.law := by
  obtain ⟨r,h⟩ := Trial.allCovers ρ bad (S (amount ps ρ k n))
  exact ⟨_,r,lt_succ_self _,h,Trial.record ρ h⟩

theorem late (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (check (family ps (probe f)) ρ) := by
  intro b
  let k := S b
  obtain ⟨K,r,hK,g,_⟩ := supply ps ρ bad k k
  have desc : Definable (look ρ f k K r) := by
    let σ := ext r (ext K (ext k ρ))
    apply Cutoff.dp_sat f (fun e : Fin 1 → M => ext (e 0) σ)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var (n := 1) 0
    · exact dt_const (n := 1) (σ j)
  obtain ⟨u,_,bits⟩ := comprehension desc k
  exact ⟨k,u,lt_succ_self _,(atFamily ps (probe f) ρ k u).mpr
    ⟨K,r,hK,g,(atProbe ρ f k u K r).mpr bits⟩⟩

theorem realize (bad : SatCtx (base ρ) I.Schedule.bad) (a b n : M) :
    ∃ k K r, lt a k ∧ lt b k ∧ lt n k ∧ lt (amount ps ρ k n) K ∧
      sat (ext r (ext K (base ρ))) I.datum.trial ∧
      ¬ sat (ext r (ext K (base ρ))) I.datum.hit ∧
      sat (ext r (ext K (base ρ))) H6.r.plan.schedule.tests ∧
      sat (Trial.scene ρ K r) E.Coded.restriction.law ∧
      ∀ i, lt i a →
        (sat (ext i ρ) (readF (family ps (probe f))) ↔ look ρ f k K r i) := by
  let P := family ps (probe f)
  obtain ⟨k,u,hk,h,read⟩ := (late ps ρ f bad).matchAt (LabelProfiles.binary P ρ)
    a (add a (add b n))
  obtain ⟨K,r,high,g,p⟩ := (atFamily ps (probe f) ρ k u).mp h
  obtain ⟨ha,hbn⟩ := Cutoff.split_lt hk
  obtain ⟨hb,hn⟩ := Cutoff.split_lt hbn
  have enough : lt (amount ps ρ k n) K := lt_trans
    (add_lt_add_left (add_lt_add_left (add_lt_add_left (add_lt_add_left hn _) _) _) _) high
  obtain ⟨both,tests⟩ := (sat_and ..).mp g
  obtain ⟨trial,fail⟩ := (sat_and ..).mp both
  refine ⟨k,K,r,ha,hb,hn,enough,trial,fail,tests,Trial.record ρ g,?_⟩
  intro i hi
  exact (atRead P ρ i).trans
    ((read i hi).trans ((atProbe ρ f k u K r).mp p i (lt_trans hi ha)))

#print axioms atFamily
#print axioms supply
#print axioms late
#print axioms realize
end LTF.TOP2.Branch.Demand
