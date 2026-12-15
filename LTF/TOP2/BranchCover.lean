import LTF.TOP2.BranchFormula

/-!
# Simultaneous observations of arbitrarily late realizations

The original eight parameters stay fixed. The observation also sees
the new count and the realization at that count. Observations are
encoded together before applying prefix selection. Both signs of
every queried bit are then witnessed on one realization.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.H6.Names.Code (digit sat_digit)
variable {M : Type} [Ops M] (g : Form 5) (f : Form 11) (ρ : Fin 8 → M)

def base : Fin 3 → M := fun j => ρ (param 5 j)

def Good (k r : M) := sat (ext r (ext k (base ρ))) g

def Test (k r i : M) := sat (ext i (ext r (ext k ρ))) f

private def guardF : Form 11 :=
  g.sub (Fin.cases (.var 0) (Fin.cases (.var 1) (fun j => .var (param 8 j))))

private def probeF : Form 12 :=
  f.sub (Fin.cases (.var 0) (Fin.cases (.var 1) (Fin.cases (.var 2)
    (fun j => .var (param 4 j)))))

def certificate : Form 10 :=
  .ex (.and (guardF g) (.all (.imp (.lt (.var 0) (.var 2))
    (.iff (digit (.var 3) (.var 0)) (probeF f)))))

private theorem atGuard (v k r : M) :
    sat (ext r (ext k (ext v ρ))) (guardF g) ↔ Good g ρ k r := by
  rw [guardF,sat_sub,Good]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ g)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j <;> rfl

private theorem atProbe (v k r i : M) :
    sat (ext i (ext r (ext k (ext v ρ)))) (probeF f) ↔ Test f ρ k r i := by
  rw [probeF,sat_sub,Test]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ f)
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  refine Fin.cases ?_ (fun c => ?_) b
  · rfl
  refine Fin.cases ?_ (fun d => ?_) c <;> rfl

theorem atCertificate (k v : M) :
    check (certificate g f) ρ k v ↔
      ∃ r, Good g ρ k r ∧ ∀ i, lt i k → (bit v i ↔ Test f ρ k r i) := by
  rw [check,certificate,sat_ex]
  apply exists_congr
  intro r
  simp only [sat_and,atGuard,sat,sat_iff,sat_digit,atProbe]
  <;> rfl

def answer : Form 9 := readF (certificate g f)

variable [IsPA M]

theorem lateCover (all : ∀ k, ∃ r, Good g ρ k r) :
    Late (check (certificate g f) ρ) := by
  intro b
  obtain ⟨r,ok⟩ := all (S b)
  have test : Definable (Test f ρ (S b) r) := by
    let σ := ext r (ext (S b) ρ)
    apply Cutoff.dp_sat f (fun e : Fin 1 → M => ext (e 0) σ)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dt_var (n := 1) 0
    · exact dt_const (n := 1) (σ j)
  obtain ⟨v,_,bits⟩ := comprehension test (S b)
  exact ⟨S b,v,lt_succ_self _,(atCertificate g f ρ (S b) v).mpr ⟨r,ok,bits⟩⟩

theorem realize (all : ∀ k, ∃ r, Good g ρ k r) (n b : M) :
    ∃ k r, lt b k ∧ lt n k ∧ Good g ρ k r ∧
      ∀ i, lt i n → (sat (ext i ρ) (answer g f) ↔ Test f ρ k r i) := by
  obtain ⟨k,v,hk,hv,bits⟩ := (lateCover g f ρ all).matchAt
    (LabelProfiles.binary (certificate g f) ρ) n (add b n)
  obtain ⟨r,ok,look⟩ := (atCertificate g f ρ k v).mp hv
  have hn := lt_of_le_of_lt (le_add_left b n) hk
  refine ⟨k,r,lt_of_le_of_lt (le_add_right b n) hk,hn,ok,fun i hi => ?_⟩
  exact (atRead (certificate g f) ρ i).trans
    ((bits i hi).trans (look i (lt_trans hi hn)))

#print axioms atCertificate
#print axioms lateCover
#print axioms realize
end LTF.TOP2.Branch
