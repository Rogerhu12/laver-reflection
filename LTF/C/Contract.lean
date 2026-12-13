import LTF.C.Statement

/-! Boundary for a two-register numeral generator. The rule converting a
pointwise theorem to the generator's wrapper is proved in Hilbert syntax.
The bound variable 0 in the inner denial deliberately shadows the threshold. -/
namespace LTF.C.Statement
open Hilbert Hilbert.Formula

def inductiveAtZero :=
  let base := all 4 (imp (all 7 (neg (mem 7 4))) (mem 4 3))
  let step := all 4 (imp (mem 4 3) (all 5 (imp (successor 4 5) (mem 5 3))))
  all 3 (imp base (imp step (mem 0 3)))

def denial (E : Formula) :=
  all 1 (imp (successor 0 1) (all 0 (imp (successor 1 0) (neg E))))

def contract (E S : Formula) := all 0 (imp inductiveAtZero (imp (neg (denial E)) S))

def pointwise := body inductiveAtZero embedding sigma
def target := contract embedding sigma

theorem target_closed (x : Nat) : target.occurs x = false := by
  by_cases h : x = 0
  · simp [target,contract,occurs,h]
  have e := embedding_free x h
  have s := sigma_free x h
  simp [target,contract,denial,inductiveAtZero,successor,Formula.iff,conj,occurs,h,e,s,bne]
  <;> grind (splits := 22)

theorem safeBack {n : Nat} (p : Sat.Form n) (v : Fin n → Nat) (d : Nat) (hd : 2 < d) :
    (Sat.name p v d).allowed 2 0 = true := by
  induction p generalizing d with
  | eq | mem => rfl
  | neg _ ih => exact ih _ _ hd
  | and _ _ ih jh => simp [Sat.name,conj,allowed,ih _ _ hd,jh _ _ hd]
  | ex _ ih =>
    simp [Sat.name,ex,allowed,show d ≠ 0 by omega,ih _ (d+1) (by omega)]

theorem nameBack {n : Nat} (p : Sat.Form n) (v : Fin n → Nat) (d : Nat) (hd : 2 < d) :
    (Sat.name p v d).change 2 0 = Sat.name p (fun i => if v i = 2 then 0 else v i) d := by
  induction p generalizing d with
  | eq | mem => rfl
  | neg _ ih => simp [Sat.name,change,ih _ _ hd]
  | and _ _ ih jh => simp [Sat.name,conj,change,ih _ _ hd,jh _ _ hd]
  | ex _ ih =>
    have e : (fun i => if Sat.push d v i = 2 then 0 else Sat.push d v i) =
        Sat.push d (fun i => if v i = 2 then 0 else v i) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [show d ≠ 2 by omega]
      | succ j => simp
    simp only [Sat.name,ex,change,ite_eq_right (show d ≠ 2 by omega),ih _ (d+1) (by omega),e]

structure Ports (E S : Formula) : Prop where
  e2 : E.occurs 2 = false
  s1 : S.occurs 1 = false
  s2 : S.occurs 2 = false
  clear : (E.change 0 2).occurs 0 = false
  safe : (E.change 0 2).allowed 2 0 = true
  back : (E.change 0 2).change 2 0 = E

theorem ports : Ports embedding sigma := by
  refine ⟨embedding_free _ (by decide),sigma_free _ (by decide),sigma_free _ (by decide),?_,?_,?_⟩
  · rw [shift_embedding]
    exact slot_free _ _ _ (by decide)
  · rw [shift_embedding]
    exact safeBack _ _ _ (by decide)
  · rw [shift_embedding]
    exact nameBack World.graphFormula.val (fun _ => 2) 3 (by decide)

def lowerDenial (E : Formula) := all 2 (imp (successor 1 2) (neg (E.change 0 2)))
def newDenial (E : Formula) := all 0 (imp (successor 1 0) (neg E))

/-- Rebind after generalizing over slot 2, so slot 0 can be reused safely. -/
def reuse {E S : Formula} (h : Ports E S) : Tree (imp (lowerDenial E) (newDenial E)) := by
  let q := imp (successor 1 2) (neg (E.change 0 2))
  have ok : q.allowed 2 0 = true := by
    simp [q,allowed,successor,Formula.iff,conj,h.safe]
  have eq : q.change 2 0 = imp (successor 1 0) (neg E) := by
    simp [q,change,h.back,successor,Formula.iff,conj]
  have fr : Fresh 0 [lowerDenial E] := by
    simp [Fresh,lowerDenial,occurs,successor,Formula.iff,conj,h.clear]
  have d : Seq [lowerDenial E] (all 2 q) := Seq.top
  exact (Seq.gen 0 (eq ▸ d.inst 0 ok) fr).intro.proof

def convert {E S : Formula} (h : Ports E S) :
    Tree (imp (body inductiveAtZero E S) (contract E S)) := by
  let P := body inductiveAtZero E S
  let Δ := [neg S,neg (denial E),inductiveAtZero,P]
  have f0 : Fresh 0 [P] := by simp [Fresh,P,body,occurs]
  have f1 : Fresh 1 Δ := by
    simp [Fresh,Δ,denial,P,body,occurs,h.s1,inductiveAtZero,successor,Formula.iff,conj]
  have f2 : Fresh 2 (successor 0 1 :: Δ) := by
    simp [Fresh,Δ,denial,P,body,occurs,h.s2,h.e2,inductiveAtZero,successor,Formula.iff,conj]
  have r : Seq Δ P := Seq.top.weak.weak.weak
  have n : Seq Δ inductiveAtZero := Seq.top.weak.weak
  have d : Seq Δ (neg (denial E)) := Seq.top.weak
  have cut : Seq Δ (denial E) := by
    apply Seq.gen 1 _ f1
    apply Seq.intro
    apply (Seq.mp.liftTree (reuse h)).mp
    apply Seq.gen 2 _ f2
    apply Seq.intro
    have a := ((r.spec.mp n).spec.weak.mp Seq.top).spec.weak.mp Seq.top
    exact Seq.deny (a.weak.mp Seq.top) (Seq.top.weak.weak.weak)
  exact (Seq.gen 0 (Seq.raa cut d).intro.intro f0).intro.proof

def toGenerator : Tree (imp pointwise target) := convert ports

variable {U : Type} (W : World U) (ρ : Nat → U)

theorem inductive_eval : holds W.mem ρ inductiveAtZero ↔ W.mem (ρ 0) W.omega := by
  have h : holds W.mem ρ inductiveAtZero ↔
      ∀ A, (∀ x, (∀ y, ¬ W.mem y x) → W.mem x A) →
        (∀ x, W.mem x A → ∀ y, y = W.succ x → W.mem y A) → W.mem (ρ 0) A := by
    simp only [inductiveAtZero,holds,succ_eval W _ 4 5 (by decide) (by decide),
      Formula.set,↓reduceIte]
    rfl
  apply h.trans
  constructor
  · intro k
    apply k W.omega
    · intro x hx
      have e := W.ext x W.empty fun z => iff_of_false (hx z) (W.no_mem _)
      rw [e]
      exact W.num_omega 0
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := (W.mem_omega _).mp hx
      rw [hy]
      exact W.num_omega (i+1)
  · intro k A zero step
    obtain ⟨n,hn⟩ := (W.mem_omega _).mp k
    rw [hn]
    clear hn
    induction n with
    | zero => exact zero W.empty W.no_mem
    | succ n ih => exact step _ ih _ rfl

theorem pointwise_model : holds W.mem ρ pointwise := by
  have h := model W ρ
  rw [uniform,body,holds] at h
  rw [pointwise,body,holds]
  intro x
  rw [holds,inductive_eval]
  exact fun hx => h x ((guard_eval W _).mpr hx)

theorem target_model : holds W.mem ρ target := by
  rw [target,contract,holds]
  intro x
  rw [holds,inductive_eval]
  change W.mem x W.omega → _
  intro hx
  obtain ⟨k,rfl⟩ := (W.mem_omega _).mp hx
  let a := Formula.set ρ 0 (W.num k)
  rw [holds,sigma_eval W a k rfl,holds]
  intro h
  apply W.upper_sigma_eval
  apply Classical.byContradiction
  intro n
  apply h
  rw [denial,holds]
  intro y
  rw [holds,succ_eval _ _ _ _ (by decide) (by decide)]
  change y = W.num (k+1) → _
  intro hy
  subst y
  rw [holds]
  intro z
  rw [holds,succ_eval _ _ _ _ (by decide) (by decide)]
  change z = W.num (k+2) → _
  intro hz
  subst z
  rw [holds,embedding]
  exact fun e => n ((embedding_eval W (Formula.set (Formula.set a 1 (W.num (k+1))) 0
    (W.num (k+2))) 0 (k+2) (by decide) rfl).mp e)

end LTF.C.Statement
