import LTF.UD1.GraphLink

/-! Uniqueness of an arithmetic node at external variable names.
Both graph observations are tested at the very same input witnesses.
The unique value in the graph law stays locally bound. -/
namespace LTF.UD1.LinkUnique
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (Kind raw canonical atScope edge)

def law (k : Kind) := graphLaw (raw k)
private def resultAt (k : Kind) (z : Nat) := atScope k 160 140 141 z
private def record (k : Kind) := conj (GraphForm.number 142) (conj (resultAt k 142)
  (all 143 (imp (resultAt k 143) (eq 142 143))))
private def normal (k : Kind) := all 140 (all 141 (imp
  (conj (GraphForm.number 140) (GraphForm.number 141)) (ex 142 (record k))))

private theorem normalEq (k : Kind) : law k = normal k := by
  unfold law graphLaw
  rw [GraphNat.at160 140 (by decide),GraphNat.at160 141 (by decide),
    GraphNat.at160 142 (by decide),
    GraphLink.literal k (140 : Fin 160) 141 142 (by decide) (by decide),
    GraphLink.literal k (140 : Fin 160) 141 143 (by decide) (by decide)]
  rfl

private def arguments (k : Kind) :
    Rule (resultAt k 144) (conj (GraphForm.number 140) (GraphForm.number 141)) := by
  have h : Seq [resultAt k 144] (resultAt k 144) := Seq.top
  cases k <;> exact (Seq.pair h.first h.second.first).intro.proof

private def given (k : Kind) := conj (normal k) (conj (resultAt k 144) (resultAt k 143))

private theorem freshAt (k : Kind) : (given k).occurs 142 = false := by
  cases k <;> decide

private theorem safeAt (k : Kind) :
    (imp (resultAt k 143) (eq 142 143)).allowed 143 144 = true := by
  cases k <;> decide

private def localUnique (k : Kind) : Rule (given k) (eq 144 143) := by
  have h : Seq [given k] (given k) := Seq.top
  have p := (Seq.mp.liftTree (arguments k)).mp h.second.first
  have d : Seq [given k] (eq 144 143) := by
    apply Seq.obtainEx (h.first.spec.spec.mp p) _ (by simp [Fresh,freshAt]) (by decide)
    have c : Seq [record k,given k] (record k) := Seq.top
    have x : Seq [record k,given k] (imp (resultAt k 144) (eq 142 144)) := by
      have v := c.second.second.inst 144 (safeAt k)
      simpa [change,resultAt,GraphLink.move (m:=160) (i:=143) k (by decide) (by decide),
        GraphMove.replace] using v
    have a := x.mp h.second.first.weak
    have b := c.second.second.spec.mp h.second.second.weak
    exact eqMove a b rfl
  exact d.intro.proof

def outside (x : Nat) := x < 140 ∨ 144 < x
def external (x y z w : Nat) := outside x ∧ outside y ∧ outside z ∧ outside w

private theorem freshResult (k : Kind) (i : Nat) (h : i = 143 ∨ i = 144) :
    (canonical k 160).occurs i = false := by
  rcases h with rfl | rfl <;> cases k <;> decide

private theorem freshLaw (k : Kind) (i : Nat) (h : 140 ≤ i ∧ i ≤ 144) :
    (normal k).occurs i = false := by
  have t : i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 := by omega
  rcases t with rfl | rfl | rfl | rfl | rfl <;> cases k <;> decide

private theorem freshEdge (k : Kind) (x y z i : Nat)
    (a : i ≠ x) (b : i ≠ y) (c : i ≠ z) (h : 140 ≤ i ∧ i ≤ 144) :
    (edge k x y z).occurs i = false := by
  by_cases d : i = 140
  · simp [d,edge,occurs]
  by_cases e : i = 141
  · subst i
    simp [edge,occurs,a]
  by_cases f : i = 142
  · subst i
    simp [edge,occurs,a,b]
  have r := freshResult k i (by omega)
  simp [edge,occurs,a,b,c,r]

def pairAt (k : Kind) (x y z w : Nat) :=
  conj (normal k) (conj (edge k x y z) (edge k x y w))

private theorem free {x y z w : Nat} (k : Kind) (a : external x y z w)
    {i : Nat} (h : 140 ≤ i ∧ i ≤ 144) : (pairAt k x y z w).occurs i = false := by
  unfold external outside at a
  have r := freshEdge k x y z i (by omega) (by omega) (by omega) h
  have t := freshEdge k x y w i (by omega) (by omega) (by omega) h
  simp [pairAt,conj,occurs,r,t,freshLaw k i h]

def aliasAt (x i : Nat) : Tree (ex i (eq x i)) := by
  have n : Seq [all i (neg (eq x i))] (all i (neg (eq x i))) := Seq.top
  have r : Seq [all i (neg (eq x i))] (neg (eq x x)) := by
    simpa [change] using n.inst x rfl
  exact (Seq.deny (Seq.ax (.refl x)) r).proof

private def output (k : Kind) (x : Nat) := all 142 (imp (eq x 142) (canonical k 160))

private theorem safeResult (k : Kind) {i : Nat} (h : i = 143 ∨ i = 144) :
    (canonical k 160).allowed 142 i = true := by
  rcases h with rfl | rfl <;> cases k <;> decide

private def readValue {k : Kind} {x i : Nat} {Γ : List Formula}
    (h : Seq Γ (output k x)) (v : Seq Γ (eq x i)) (a : outside x)
    (b : i = 143 ∨ i = 144) : Seq Γ (resultAt k i) := by
  have w := h.inst i (by simp [allowed,safeResult k b])
  have n : x ≠ 142 := by unfold outside at a; omega
  have t : Seq Γ (imp (eq x i) (resultAt k i)) := by
    simpa [canonical,resultAt,change,n,
      GraphLink.move (m:=160) (i:=142) k (by decide) (by decide),GraphMove.replace] using w
  exact t.mp v

private def context (k : Kind) (x y z w : Nat) :=
  [eq w 143,eq z 144,eq y 141,eq x 140,pairAt k x y z w]

private def compareAt (k : Kind) {x y z w : Nat} (a : external x y z w) :
    Seq (context k x y z w) (eq z w) := by
  let Γ := context k x y z w
  have h : Seq Γ (pairAt k x y z w) := Seq.top.weak.weak.weak.weak
  have l : Seq Γ (eq x 140) := Seq.top.weak.weak.weak
  have r : Seq Γ (eq y 141) := Seq.top.weak.weak
  have p : Seq Γ (eq z 144) := Seq.top.weak
  have q : Seq Γ (eq w 143) := Seq.top
  have u : Seq Γ (output k z) := (h.second.first.spec.mp l).spec.mp r
  have v : Seq Γ (output k w) := (h.second.second.spec.mp l).spec.mp r
  have b := readValue u p a.2.2.1 (Or.inr rfl)
  have c := readValue v q a.2.2.2 (Or.inl rfl)
  have e := (Seq.mp.liftTree (localUnique k)).mp (Seq.pair h.first (Seq.pair b c))
  have f : 144 ≠ z := by unfold external outside at a; omega
  have g : 143 ≠ w := by unfold external outside at a; omega
  have j : z ≠ 143 := by unfold external outside at a; omega
  have x' : Seq Γ (eq 144 z) := by
    have n : Seq (neg (eq 144 z)::Γ) (neg (eq 144 z)) := Seq.top
    have t : Seq (neg (eq 144 z)::Γ) (neg (eq 144 144)) := by
      simpa [change,f] using eqMove p.weak n rfl
    exact Seq.raa (Seq.ax (.refl 144)) t
  have y' : Seq Γ (eq 143 w) := by
    have n : Seq (neg (eq 143 w)::Γ) (neg (eq 143 w)) := Seq.top
    have t : Seq (neg (eq 143 w)::Γ) (neg (eq 143 143)) := by
      simpa [change,g] using eqMove q.weak n rfl
    exact Seq.raa (Seq.ax (.refl 143)) t
  have s : Seq Γ (eq z 143) := eqMove x' e rfl
  simpa [change,j] using eqMove y' s rfl

private def detach (k : Kind) {x y z w : Nat} (a : external x y z w) :
    Rule (pairAt k x y z w) (eq z w) := by
  let H := pairAt k x y z w
  have i : H.occurs 140 = false := free k a (by decide)
  have j : H.occurs 141 = false := free k a (by decide)
  have l : H.occurs 144 = false := free k a (by decide)
  have m : H.occurs 143 = false := free k a (by decide)
  have b := a
  unfold external outside at b
  have d : Seq [H] (eq z w) := by
    apply Seq.obtainEx (Seq.mp.liftTree (aliasAt x 140)) _ (by simp [Fresh,i])
      (by simp [occurs]; omega)
    apply Seq.obtainEx (Seq.mp.liftTree (aliasAt y 141)) _
      (by simp [Fresh,j,occurs]; omega) (by simp [occurs]; omega)
    apply Seq.obtainEx (Seq.mp.liftTree (aliasAt z 144)) _
      (by simp [Fresh,l,occurs]; omega) (by simp [occurs]; omega)
    apply Seq.obtainEx (Seq.mp.liftTree (aliasAt w 143)) _
      (by simp [Fresh,m,occurs]; omega) (by simp [occurs]; omega)
    exact compareAt k a
  exact d.intro.proof

def derive (k : Kind) {x y z w : Nat} (a : external x y z w) :
    Rule (conj (law k) (conj (edge k x y z) (edge k x y w))) (eq z w) := by
  rw [normalEq]
  exact detach k a

#print axioms derive

end LTF.UD1.LinkUnique
