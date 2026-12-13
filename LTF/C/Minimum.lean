import LTF.C.Hilbert

/-!
# Syntactic least-element principle

Separate the elements of A satisfying the matrix, then apply foundation
to that set. Element names 0, 1 and 2 are used for the matrix argument,
the selected point and a potential predecessor. The matrix can have any
finite list of additional free parameters. We reserve 7 for the bound
variable of the empty-set test. The last example applies this proof to
the diagonal of a binary relation, with no ordinal assumption.
-/
namespace LTF.C.Hilbert
open Formula

namespace Formula

theorem above (p : Formula) {v : Nat} (hv : p.bound ≤ v) : p.occurs v = false := by
  induction p with
  | eq i j | mem i j =>
    simp only [bound] at hv
    simp [occurs,show v ≠ i by omega,show v ≠ j by omega]
  | neg p h => exact h hv
  | imp p q hp hq =>
    simp only [bound] at hv
    simp [occurs,hp (by omega),hq (by omega)]
  | all i p hp =>
    simp only [bound] at hv
    simp [occurs,hp (by omega)]

theorem unchangedFree (p : Formula) {v x y : Nat} (hv : p.occurs v = false)
    (ne : v ≠ y) : (p.change x y).occurs v = false := by
  induction p with
  | eq i j | mem i j =>
    simp [occurs] at hv
    simp only [change,occurs]
    split <;> split <;> simp_all
  | neg p h => exact h hv
  | imp p q hp hq =>
    simp [occurs] at hv
    simp [change,occurs,hp hv.1,hq hv.2]
  | all i p hp =>
    by_cases h : v = i
    · simp [change,occurs,h]
    have k : p.occurs v = false := by simpa [occurs,h] using hv
    simp only [change,occurs]
    split <;> simp [k,hp k]

/-- Premise for finding a member of the definable subset. -/
def inhabited (p : Formula) := ex 0 (conj (mem 0 p.domain) p)

def meets (p : Formula) (i : Nat) := conj (mem i p.domain) (p.change 0 i)

def minimal (p : Formula) := ex 1
  (conj (p.meets 1) (all 2 (imp (mem 2 1) (neg (p.meets 2)))))

def minimumSentence (p : Formula) := closed (all p.domain (imp p.inhabited p.minimal))

structure Names (p : Formula) : Prop where
  space : 7 < p.subset
  one : p.occurs 1 = false
  two : p.occurs 2 = false
  atOne : p.allowed 0 1 = true
  atTwo : p.allowed 0 2 = true

variable {p : Formula}

theorem Names.context {i : Nat} (h : Names p) (lt : i < 3) (free : p.occurs i = false) :
    Fresh i [p.defining,p.inhabited] := by
  have h' := h.space
  unfold subset at h'
  have a : i ≠ p.domain := by omega
  have b : i ≠ p.subset := by unfold subset; omega
  simp [Fresh,defining,inhabited,ex,iff,conj,occurs,a,b,free, bne]
  <;> grind

theorem Names.outer (h : Names p) : Fresh p.subset [p.inhabited] ∧
    p.minimal.occurs p.subset = false := by
  have h' := h.space
  have n : p.subset ≠ p.domain := by unfold subset; omega
  have n₀ : p.subset ≠ 0 := by omega
  have n₁ : p.subset ≠ 1 := by omega
  have n₂ : p.subset ≠ 2 := by omega
  have v : p.occurs p.subset = false := p.above (by unfold subset domain; omega)
  have v₁ := unchangedFree (x:=0) p v n₁
  have v₂ := unchangedFree (x:=0) p v n₂
  simp [Fresh,inhabited,minimal,meets,ex,conj,occurs,n,n₀,n₁,n₂,v,v₁,v₂]

theorem Names.inner (h : Names p) :
    Fresh 2 [memberMin p.subset,p.defining,p.inhabited] := by
  have h' := h.space
  apply (h.context (by decide) h.two).cons
  simp [memberMin,conj,occurs,show 2 ≠ p.subset by omega]

end Formula

variable {p : Formula} {Γ : List Formula}

def separationAt (p : Formula) : Seq Γ (ex p.subset p.defining) :=
  let s := all p.domain (ex p.subset p.defining)
  let d := Tree.omitBind s s.bound (Tree.leaf (.separation p))
  Seq.mp.liftTree d.specSelf

def foundationAt (j : Nat) (h : 7 < j) : Seq Γ (regularAt j) := by
  have f : (regularAt 0).allowed 0 j = true := by
    have a : 7 ≠ j := by omega
    have b : 1 ≠ j := by omega
    have c : 2 ≠ j := by omega
    simp [regularAt,memberMin,allowed,conj,ex,a,b,c]
  exact (Seq.ax .foundation).inst j f

def atIndex (d : Seq Γ p.defining) (i : Nat) (ok : p.allowed 0 i = true) :
    Seq Γ (iff (mem i p.subset) (p.meets i)) := by
  have h : (iff (mem 0 p.subset) (conj (mem 0 p.domain) p)).allowed 0 i = true := by
    simp [iff,conj,allowed,ok]
  have z := d.inst i h
  have a : p.domain ≠ 0 := by unfold domain; omega
  have b : p.subset ≠ 0 := by unfold subset; omega
  simpa only [change,iff,conj,meets,↓reduceIte,ite_eq_right a,ite_eq_right b] using z

/-- Membership in the separated subset at the chosen point, obtained
without assuming the set has any globally definable selector. -/
def select (h : p.Names) :
    Seq [p.defining,p.inhabited] (ex 1 (memberMin p.subset)) := by
  apply (foundationAt p.subset h.space).mp
  apply Seq.obtainEx (Seq.top.weak : Seq [p.defining,p.inhabited] p.inhabited)
  · have d : Seq [p.defining,p.inhabited] p.defining := Seq.top
    let Δ := [conj (mem 0 p.domain) p, p.defining, p.inhabited]
    have u : Seq Δ (mem 0 p.subset) := d.spec.second.weak.mp Seq.top
    apply Seq.deny u.weak
    have t : Seq (all 7 (neg (mem 7 p.subset)) :: Δ) (all 7 (neg (mem 7 p.subset))) := Seq.top
    have h' := h.space
    simpa [change,show p.subset ≠ 7 by omega] using t.inst 0 rfl
  · simp [Fresh,defining,inhabited,ex,occurs]
  · simp [occurs,subset]

/-- Minimality is inherited by every predecessor through the defining
biconditional. Both directions of that biconditional are used. -/
def convertMin (h : p.Names) :
    Seq [memberMin p.subset,p.defining,p.inhabited] p.minimal := by
  let Δ := [memberMin p.subset,p.defining,p.inhabited]
  have m : Seq Δ (memberMin p.subset) := Seq.top
  have d : Seq Δ p.defining := Seq.top.weak
  apply Seq.witness 1
  apply Seq.pair ((atIndex d 1 h.atOne).first.mp m.first)
  apply Seq.gen 2 _ h.inner
  apply Seq.intro
  apply Seq.deny
  · exact (atIndex d 2 h.atTwo).second.weak.weak.mp Seq.top
  · exact (m.second.spec.weak.mp Seq.top).weak

/-- Generation of a root proof, discharging all assumptions. -/
def minimumProof (p : Formula) (h : p.Names) : Tree p.minimumSentence := by
  have d : Seq [p.defining,p.inhabited] p.minimal := by
    apply Seq.obtainEx (select h) (convertMin h) (h.context (by decide) h.one)
    simp [minimal,ex,occurs]
  have f : Seq [p.inhabited] p.minimal :=
    Seq.obtainEx (separationAt p) d h.outer.1 h.outer.2
  exact Tree.bindAll (Tree.generalize p.domain f.intro.proof)

/-- For the Kuratowski convention, (x,x) is the singleton of the
singleton of x. The relation variable here is 9. -/
def singleton (v a t : Nat) := all t (iff (mem t v) (eq t a))

def diagonal := ex 3 (conj (singleton 3 0 5)
  (ex 4 (conj (singleton 4 3 6) (mem 4 9))))

def firstDiagonal : Tree diagonal.minimumSentence :=
  minimumProof diagonal ⟨by decide,by decide,by decide,by decide,by decide⟩

namespace Formula

def transitive (a : Nat) :=
  all 1 (imp (mem 1 a) (all 2 (imp (mem 2 1) (mem 2 a))))

def candidate (p : Formula) :=
  conj (p.meets 1) (all 2 (imp (mem 2 1) (neg (p.meets 2))))

def firstIn (p : Formula) :=
  ex 1 (conj (p.meets 1) (all 2 (imp (mem 2 1) (neg (p.change 0 2)))))

def transitiveSentence (p : Formula) := closed (all p.domain
  (imp (transitive p.domain) (imp p.inhabited p.firstIn)))

end Formula

/-- A predecessor of a point of a transitive set already lies in the
set, so the minimum excludes every predecessor satisfying the matrix. -/
def transitiveMinimumProof (p : Formula) (h : p.Names) : Tree p.transitiveSentence := by
  let Δ := [p.inhabited,transitive p.domain]
  have has : Seq Δ p.minimal := by
    let s := all p.domain (imp p.inhabited p.minimal)
    let d := Tree.omitBind s s.bound (minimumProof p h)
    exact (Seq.mp.liftTree d.specSelf).mp Seq.top
  have hs := h.space
  unfold subset at hs
  have n₁ : 1 ≠ p.domain := by omega
  have n₂ : 2 ≠ p.domain := by omega
  have fresh₁ : Fresh 1 Δ := by
    simp [Fresh,Δ,transitive,inhabited,conj,ex,occurs,n₁,h.one]
    <;> grind
  have fresh₂ : Fresh 2 (p.candidate::Δ) := by
    have f := p.unchangedFree (x:=0) (y:=1) h.two (by decide)
    simp [Fresh,Δ,transitive,inhabited,candidate,meets,conj,ex,occurs,n₂,h.two,f]
    <;> grind
  have side : p.firstIn.occurs 1 = false := by simp [firstIn,ex,occurs]
  have d : Seq (p.candidate::Δ) p.firstIn := by
    have m : Seq (p.candidate::Δ) p.candidate := Seq.top
    have t : Seq (p.candidate::Δ) (transitive p.domain) := Seq.top.weak.weak
    have pred := (t.spec.mp m.first.first).spec
    apply Seq.witness 1
    apply Seq.pair m.first
    apply Seq.gen 2 _ fresh₂
    apply Seq.intro
    have lower := pred.weak.mp Seq.top
    have no := m.second.spec.weak.mp Seq.top
    exact Seq.deny (Seq.pair lower.weak Seq.top) no.weak
  have f := Seq.obtainEx has d fresh₁ side
  exact Tree.bindAll (Tree.generalize p.domain f.intro.intro.proof)

def criticalDiagonal : Tree diagonal.transitiveSentence :=
  transitiveMinimumProof diagonal ⟨by decide,by decide,by decide,by decide,by decide⟩

end LTF.C.Hilbert
