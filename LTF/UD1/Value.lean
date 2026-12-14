import LTF.UD1.CellView
import LTF.UD1.Bounds
import LTF.UD1.PowerUnique

/-! The size occurrence is a genuine evaluation of 2^s. Its input
variable is 1, including under both quotient binders. -/
namespace LTF.UD1.View
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def sizeHyp := conj (nat 70) (conj (pow2 1 70) powLaw)

def sizeFacts : Rule packed sizeHyp := by
  have h : Seq [packed] packed := Seq.top
  have s : Seq [packed] sized := h.first.first.first
  exact (Seq.pair s.first.first.first.second.first.first
    (Seq.pair s.second.first.second.second h.first.second.second.second)).intro.proof

def rawPow (j z : Nat) := read (B.ArithGraph.exponentiation (slot 158) (slot j) (slot z))
def evalAt (j z : Nat) := ex 158 (ex 149 (conj (lit 2 158) (conj (eq j 149) (rawPow 149 z))))
def sizeTerm (z : Nat) := (evalAt 1 144).change 144 z

def enlarge : Rule (Powers.power 158 1 70) (rawPow 1 70) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def contract : Rule (rawPow 1 144) (Powers.power 158 1 144) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def readSize : Rule (evalAt 1 144) (pow2 1 144) := by
  let t := conj (lit 2 158) (conj (eq 1 149) (rawPow 149 144))
  let Γ := [t,ex 149 t,evalAt 1 144]
  have h : Seq Γ t := Seq.top
  have m : Seq Γ (imp (eq 1 50) (eq 149 50)) :=
    (Seq.ax (.eqChange 1 149 (eq 1 50) rfl)).mp h.second.first
  have v : Seq Γ (imp (eq 1 1) (eq 149 1)) := (Seq.gen 50 m (fresh (by decide +kernel))).inst 1 (by decide +kernel)
  have e := v.mp (Seq.ax (.refl 1))
  have a : Seq Γ (rawPow 1 144) := recast (eqMove e h.second.second (by decide +kernel)) (by decide +kernel)
  have r : Seq [evalAt 1 144] (pow2 1 144) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 158 (Seq.pair h.first ((Seq.mp.liftTree contract).mp a))
  exact r.intro.proof

def sizeForward : Map sizeHyp (eq 70 144) (evalAt 1 144) := by
  let t := conj (lit 2 158) (Powers.power 158 1 70)
  let r := conj (lit 2 158) (conj (eq 1 149) (rawPow 149 144))
  let Γ := [t,eq 70 144,sizeHyp]
  have h : Seq [eq 70 144,sizeHyp] sizeHyp := Seq.top.weak
  have d : Seq [eq 70 144,sizeHyp] (evalAt 1 144) := by
    apply Seq.obtainEx h.second.first _ (fresh (by decide +kernel)) (by decide +kernel)
    have a : Seq Γ t := Seq.top
    have e : Seq Γ (eq 70 144) := Seq.top.weak
    have b : Seq Γ (rawPow 1 144) := recast (eqMove e ((Seq.mp.liftTree enlarge).mp a.second) (by decide +kernel)) (by decide +kernel)
    apply Seq.witness 158
    apply Seq.deny (Seq.pair a.first (Seq.pair (Seq.ax (.refl 1)) b)).weak
    exact recast ((Seq.top : Seq (all 149 (neg r)::Γ) (all 149 (neg r))).inst 1 (by decide +kernel)) (by decide +kernel)
  exact d.intro.intro.proof

def sizeBack : Map sizeHyp (evalAt 1 144) (eq 144 70) := by
  have h : Seq [evalAt 1 144,sizeHyp] sizeHyp := Seq.top.weak
  have a := (Seq.mp.liftTree Powers.atLevel).mp h.second.second
  exact ((a.spec.mp ((Seq.mp.liftTree readSize).mp Seq.top)).mp h.second.first).intro.intro.proof

def positions := [160,161,162,163,164,165,166,167,168,169,170,171,172,173]

theorem inPositions {k : Nat} (l : 160 ≤ k) (u : k ≤ 173) : k ∈ positions := by
  simp only [positions,List.mem_cons,List.not_mem_nil]
  omega

theorem clear {h : Formula} (f : positions.all (fun i => !h.occurs i) = true) : Clear h := by
  intro k l u
  simpa using List.all_eq_true.mp f k (inPositions l u)

def substitute {h : Formula} {p q : TermView}
    (r : Map h (p 144) (q 144)) (f : h.occurs 144 = false)
    (ok : positions.all (fun i => (imp (p 144) (q 144)).allowed 144 i) = true)
    (hp : ∀ i, (p 144).change 144 i = p i)
    (hq : ∀ i, (q 144).change 144 i = q i) : Sub h p q := by
  have d : Seq [h] (imp (p 144) (q 144)) := ⟨r⟩
  have a := Seq.gen 144 d (by simp [Fresh,f])
  intro i l u
  have e := a.inst i (List.all_eq_true.mp ok i (inPositions l u))
  rw [change,hp,hq] at e
  exact e.intro.proof

def sizeSub : Sub sizeHyp (eq 70) sizeTerm :=
  substitute (p:=eq 70) (q:=sizeTerm)
    (by unfold sizeTerm; rw [change_same]; exact sizeForward)
    (by decide +kernel) (by unfold sizeTerm; rw [change_same]; decide +kernel)
    (fun _ => rfl) (by intro i; unfold sizeTerm; rw [change_same])

def withSize (a b x : Nat) :
    Map sizeHyp (entry a b x) (cell sizeTerm (eq a) (eq b) (eq x)) :=
  applyCell (clear (by decide +kernel)) sizeSub (reflSub _) (reflSub _) (reflSub _)

#print axioms sizeForward
#print axioms sizeBack
#print axioms withSize
end LTF.UD1.View
