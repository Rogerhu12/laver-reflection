import LTF.C.Signature
import LTF.C.Transport

/-!
# Induction for the intersection of the inductive sets

Infinity supplies one set closed under successor. After strengthening its
witnesses by extensionality, separation on that set gives the inductive
subset cut out by an arbitrary formula. Membership in every inductive set
is then used exactly once.
-/
namespace LTF.C.Hilbert.Induction
open Formula

private def zero (x : Nat) := all 7 (neg (mem 7 x))

def base (p : Formula) := all 4 (imp (zero 4) (p.change 0 4))
def step (p : Formula) :=
  all 4 (imp (p.change 0 4) (all 5 (imp (succAt 4 5) (p.change 0 5))))
def result (p : Formula) := all 0 (imp Statement.inductiveAtZero p)
def principle (p : Formula) := imp (base p) (imp (step p) (result p))

structure Slots (p : Formula) : Prop where
  space : 7 < p.domain
  four : p.occurs 4 = false
  five : p.occurs 5 = false
  atFour : p.allowed 0 4 = true
  atFive : p.allowed 0 5 = true

private def hasZero (j : Nat) := all 4 (imp (zero 4) (mem 4 j))
private def hasStep (j : Nat) :=
  all 4 (imp (mem 4 j) (all 5 (imp (succAt 4 5) (mem 5 j))))
private def inductiveSet (j : Nat) := conj (hasZero j) (hasStep j)

private def initial (x : Nat) := conj (zero x) (mem x 6)
private def following (y : Nat) := conj (succAt 4 y) (mem y 6)
private def weakSet :=
  conj (ex 4 (initial 4)) (all 4 (imp (mem 4 6) (ex 5 (following 5))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {p q : Formula} {Γ : List Formula}

/-- Rename an existential by instantiating the universal in its negation. -/
private def changeEx {i j : Nat} (d : Seq Γ (ex i p)) (fi : Fresh i Γ)
    (fr : q.occurs i = false) (ok : q.allowed j i = true)
    (e : q.change j i = p) : Seq Γ (ex j q) := by
  have r : Seq (all j (neg q)::Γ) (all j (neg q)) := Seq.top
  have u : Seq (all j (neg q)::Γ) (neg (q.change j i)) := r.inst i ok
  rw [e] at u
  exact Seq.deny (Seq.gen i u (fi.cons (by simp [occurs,fr]))) d.weak

private def zeroIn (ht : Tree (imp (zero 8) (imp (zero 4) (imp (mem 8 6) (mem 4 6))))) :
    Seq [weakSet] (hasZero 6) := by
  have w : Seq [weakSet] weakSet := Seq.top
  have z : Seq [weakSet] (ex 8 (initial 8)) :=
    changeEx w.first (fresh (by decide)) (by decide) (by decide) rfl
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx z.weak _ (fresh (by decide)) (by decide)
  have a : Seq [initial 8,zero 4,weakSet] (initial 8) := Seq.top
  exact (((Seq.mp.liftTree ht).mp a.first).mp Seq.top.weak).mp a.second

private def stepIn (ht : Tree (imp (succAt 4 8) (imp (succAt 4 5)
    (imp (mem 8 6) (mem 5 6))))) : Seq [weakSet] (hasStep 6) := by
  have w : Seq [weakSet] weakSet := Seq.top
  have u : Seq [mem 4 6,weakSet] (ex 5 (following 5)) := w.second.spec.weak.mp Seq.top
  have z : Seq [mem 4 6,weakSet] (ex 8 (following 8)) :=
    changeEx u (fresh (by decide)) (by decide) (by decide) rfl
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.obtainEx z.weak _ (fresh (by decide)) (by decide)
  have a : Seq [following 8,succAt 4 5,mem 4 6,weakSet] (following 8) := Seq.top
  exact (((Seq.mp.liftTree ht).mp a.first).mp Seq.top.weak).mp a.second

private def strong (hz : Tree (imp (zero 8) (imp (zero 4) (imp (mem 8 6) (mem 4 6)))))
    (hs : Tree (imp (succAt 4 8) (imp (succAt 4 5) (imp (mem 8 6) (mem 5 6))))) :
    Seq [] (ex 6 (inductiveSet 6)) := by
  have inf : Seq [] (ex 6 weakSet) := Seq.ax .infinity
  exact Seq.obtainEx inf (Seq.witness 6 (Seq.pair (zeroIn hz) (stepIn hs)))
    (fresh (by decide)) (by decide)

private def renamed (h : Seq [] (ex 6 (inductiveSet 6))) (j : Nat) (hj : 7 < j) :
    Tree (ex j (inductiveSet j)) := by
  have f : (inductiveSet j).occurs 6 = false := by
    simp [inductiveSet,hasZero,hasStep,zero,succAt,Formula.iff,conj,occurs,show 6 ≠ j by omega]
  have a : (inductiveSet j).allowed j 6 = true := by
    simp [inductiveSet,hasZero,hasStep,zero,succAt,Formula.iff,conj,allowed]
  have e : (inductiveSet j).change j 6 = inductiveSet 6 := by
    simp [inductiveSet,hasZero,hasStep,zero,succAt,Formula.iff,conj,change,
      show 4 ≠ j by omega,show 5 ≠ j by omega,show 7 ≠ j by omega]
  exact (changeEx h (fresh (by decide)) f a e).proof

private theorem moved (p : Formula) {j : Nat} (h : j ≠ 0) :
    (p.change 0 j).occurs 0 = false := by
  induction p with
  | eq i k | mem i k =>
    simp only [change,occurs]
    split <;> split <;> simp_all <;> omega
  | neg p ih => exact ih
  | imp p q ih jh => simp [change,occurs,ih,jh]
  | all i p ih =>
    by_cases e : i = 0
    · simp [change,occurs,e]
    · simp [change,occurs,e,ih]

private def ctx (p : Formula) := [p.defining,inductiveSet p.domain,step p,base p]

private theorem freshFour (s : Slots p) : Fresh 4 (ctx p) := by
  have a := s.space
  have b : 4 ≠ p.domain := by omega
  have c : 4 ≠ p.subset := by unfold subset; omega
  simp [Fresh,ctx,defining,inductiveSet,hasZero,hasStep,step,base,Formula.iff,conj,occurs,b,c,s.four]

private theorem freshFive (s : Slots p) : Fresh 5 (mem 4 p.subset::ctx p) := by
  have a := s.space
  have b : 5 ≠ p.domain := by omega
  have c : 5 ≠ p.subset := by unfold subset; omega
  have f := p.unchangedFree (x:=0) (y:=4) s.five (by decide)
  simp [Fresh,ctx,defining,inductiveSet,hasZero,hasStep,step,base,zero,Formula.iff,
    conj,occurs,b,c,s.five,f]

private theorem freshZero (s : Slots p) : Fresh 0 (ctx p) := by
  have a := s.space
  have b : 0 ≠ p.domain := by omega
  simp [Fresh,ctx,defining,inductiveSet,hasZero,hasStep,step,base,zero,succAt,
    Formula.iff,conj,occurs,b,moved p (j:=4) (by decide),moved p (j:=5) (by decide)]

private def cutBase (s : Slots p) : Seq (ctx p) (hasZero p.subset) := by
  have d : Seq (ctx p) p.defining := Seq.top
  have m : Seq (ctx p) (inductiveSet p.domain) := Seq.top.weak
  have z : Seq (ctx p) (base p) := Seq.top.weak.weak.weak
  apply Seq.gen 4 _ (freshFour s)
  apply Seq.intro
  exact (atIndex d 4 s.atFour).second.weak.mp
    (Seq.pair (m.first.spec.weak.mp Seq.top) (z.spec.weak.mp Seq.top))

private def cutStep (s : Slots p) : Seq (ctx p) (hasStep p.subset) := by
  have d : Seq (ctx p) p.defining := Seq.top
  have m : Seq (ctx p) (inductiveSet p.domain) := Seq.top.weak
  have z : Seq (ctx p) (step p) := Seq.top.weak.weak
  apply Seq.gen 4 _ (freshFour s)
  apply Seq.intro
  have t : Seq (mem 4 p.subset :: ctx p) (p.meets 4) :=
    (atIndex d 4 s.atFour).first.weak.mp Seq.top
  apply Seq.gen 5 _ (freshFive s)
  apply Seq.intro
  exact (atIndex d 5 s.atFive).second.weak.weak.mp (Seq.pair
    ((m.second.spec.weak.mp t.first).spec.weak.mp Seq.top)
    ((z.spec.weak.mp t.second).spec.weak.mp Seq.top))


/-- Instantiate the defining universal with the separated set. -/
private def specializeAt (n : Seq Γ Statement.inductiveAtZero) (j : Nat) (hj : 7 < j) :
    Seq Γ (imp (hasZero j) (imp (hasStep j) (mem 0 j))) := by
  let P := imp (hasZero 3) (imp (hasStep 3) (mem 0 3))
  have a : P.allowed 3 j = true := by
    simp [P,hasZero,hasStep,zero,succAt,Formula.iff,conj,allowed,
      show 4 ≠ j by omega,show 5 ≠ j by omega,show 7 ≠ j by omega]
  have e : P.change 3 j = imp (hasZero j) (imp (hasStep j) (mem 0 j)) := by
    simp [P,hasZero,hasStep,zero,succAt,Formula.iff,conj,change]
  have r : Seq Γ (all 3 P) := n
  exact e ▸ r.inst j a

private def fromCut (s : Slots p) : Seq (ctx p) (result p) := by
  have a := s.space
  have b : 7 < p.subset := by unfold subset; omega
  have d : Seq (ctx p) p.defining := Seq.top
  apply Seq.gen 0 _ (freshZero s)
  apply Seq.intro
  have n : Seq (Statement.inductiveAtZero::ctx p) Statement.inductiveAtZero := Seq.top
  have u := ((specializeAt n p.subset b).mp (cutBase s).weak).mp (cutStep s).weak
  exact (d.spec.first.weak.mp u).second

private theorem outer {i : Nat} (h : 7 < i) (v : p.occurs i = false) :
    Fresh i [step p,base p] ∧ (result p).occurs i = false := by
  have n₀ : i ≠ 0 := by omega
  have n₃ : i ≠ 3 := by omega
  have n₄ : i ≠ 4 := by omega
  have n₅ : i ≠ 5 := by omega
  have n₇ : i ≠ 7 := by omega
  have a := p.unchangedFree (x:=0) (y:=4) v n₄
  have b := p.unchangedFree (x:=0) (y:=5) v n₅
  simp [Fresh,base,step,zero,succAt,result,Statement.inductiveAtZero,Statement.successor,
    Formula.iff,conj,occurs,n₀,n₃,n₄,n₅,n₇,a,b,v]

private def separated (s : Slots p) :
    Seq [inductiveSet p.domain,step p,base p] (result p) := by
  have h := s.space
  have hs : 7 < p.subset := by unfold subset; omega
  have n₄ : p.subset ≠ 4 := by omega
  have n₅ : p.subset ≠ 5 := by omega
  have n₇ : p.subset ≠ 7 := by omega
  have nd : p.subset ≠ p.domain := by unfold subset; omega
  have f := outer hs (p.above (by unfold subset domain; omega))
  have clear : (inductiveSet p.domain).occurs p.subset = false := by
    simp [inductiveSet,hasZero,hasStep,zero,succAt,Formula.iff,conj,occurs,n₄,n₅,n₇,nd]
  exact Seq.obtainEx (separationAt p) (fromCut s) (f.1.cons clear) f.2

/-- A closed derivation is obtained by binding any additional parameters. -/
def proof (p : Formula) (s : Slots p) : Tree (principle p) := by
  have f := outer s.space (p.above (by unfold domain; omega))
  have inf := renamed (strong emptyTransport succTransport) p.domain s.space
  have r : Seq [step p,base p] (result p) :=
    Seq.obtainEx (Seq.mp.liftTree inf) (separated s) f.1 f.2
  exact r.intro.intro.proof

def closedProof (p : Formula) (s : Slots p) : Tree (principle p).closed :=
  Tree.bindAll (proof p s)

def rule (s : Slots p) (z : Tree (base p)) (k : Tree (step p)) : Tree (result p) :=
  Tree.mp (Tree.mp (proof p s) z) k


/-- Usual variable conditions without a restriction on formula size. -/
structure Clear (p : Formula) : Prop where
  four : p.occurs 4 = false
  five : p.occurs 5 = false
  atFour : p.allowed 0 4 = true
  atFive : p.allowed 0 5 = true

open Statement (inductiveAtZero)

def onNaturals (p : Formula) :=
  all 4 (imp (inductiveAtZero.change 0 4) (imp (p.change 0 4)
    (all 5 (imp (succAt 4 5) (p.change 0 5)))))

def guarded (p : Formula) := imp (base p) (imp (onNaturals p) (result p))

/-- The guard itself satisfies the base and step, directly from its
universal defining formula. -/
def natBase : Tree (base inductiveAtZero) := by
  have d : Seq [hasStep 3,hasZero 3,zero 4] (mem 4 3) := by
    have h : Seq [hasStep 3,hasZero 3,zero 4] (hasZero 3) := Seq.top.weak
    exact h.spec.mp Seq.top.weak.weak
  have z := Seq.gen 3 d.intro.intro (fresh (by decide))
  exact Tree.generalize 4 z.intro.proof

def natStep : Tree (step inductiveAtZero) := by
  let n := inductiveAtZero.change 0 4
  let Δ := [hasStep 3,hasZero 3,succAt 4 5,n]
  have a : Seq Δ (hasStep 3) := Seq.top
  have b : Seq Δ (hasZero 3) := Seq.top.weak
  have t : Seq Δ (succAt 4 5) := Seq.top.weak.weak
  have c : Seq Δ (all 3 (imp (hasZero 3) (imp (hasStep 3) (mem 4 3)))) :=
    Seq.top.weak.weak.weak
  have m := (c.spec.mp b).mp a
  have d := (a.spec.mp m).spec.mp t
  have s := Seq.gen 3 d.intro.intro (fresh (by decide))
  have k := Seq.gen 5 s.intro (fresh (by decide))
  exact Tree.generalize 4 k.intro.proof

private def joint (p : Formula) := conj inductiveAtZero p

private theorem jointSlots (h : Clear p) : Slots (joint p) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 7 < max inductiveAtZero.bound p.bound + 2
    have e : inductiveAtZero.bound = 8 := by decide
    omega
  · simp only [joint,conj,occurs,h.four,show inductiveAtZero.occurs 4 = false by decide]
    rfl
  · simp only [joint,conj,occurs,h.five,show inductiveAtZero.occurs 5 = false by decide]
    rfl
  · simp only [joint,conj,allowed,h.atFour,show inductiveAtZero.allowed 0 4 = true by decide]
    rfl
  · simp only [joint,conj,allowed,h.atFive,show inductiveAtZero.allowed 0 5 = true by decide]
    rfl

private theorem noZero (p : Formula) : Fresh 0 [onNaturals p,base p] := by
  simp [Fresh,onNaturals,base,zero,succAt,Formula.iff,conj,occurs,
    moved p (j:=4) (by decide),moved p (j:=5) (by decide),
    show (inductiveAtZero.change 0 4).occurs 0 = false by decide]

private theorem noFive (h : Clear p) :
    Fresh 5 (conj (inductiveAtZero.change 0 4) (p.change 0 4)::[onNaturals p,base p]) := by
  have f := p.unchangedFree (x:=0) (y:=4) h.five (by decide)
  simp [Fresh,onNaturals,base,zero,conj,occurs,f,
    show (inductiveAtZero.change 0 4).occurs 5 = false by decide]

/-- Guarded induction only uses the successor premise for natural
predecessors. The stronger predicate contains the guard and therefore
always has enough room for the two separation witnesses. -/
def guardedProof (p : Formula) (h : Clear p) : Tree (guarded p) := by
  let Δ := [onNaturals p,base p]
  have f : Fresh 4 Δ := by simp [Fresh,Δ,onNaturals,base,occurs]
  have b : Seq Δ (base p) := Seq.top.weak
  have k : Seq Δ (onNaturals p) := Seq.top
  have nb : Seq Δ (base inductiveAtZero) := Seq.mp.liftTree natBase
  have nk : Seq Δ (step inductiveAtZero) := Seq.mp.liftTree natStep
  have jb : Seq Δ (base (joint p)) := by
    apply Seq.gen 4 _ f
    apply Seq.intro
    exact Seq.pair (nb.spec.weak.mp Seq.top) (b.spec.weak.mp Seq.top)
  have jk : Seq Δ (step (joint p)) := by
    apply Seq.gen 4 _ f
    apply Seq.intro
    let r := conj (inductiveAtZero.change 0 4) (p.change 0 4)
    have t : Seq (r::Δ) r := Seq.top
    have a := (k.spec.weak.mp t.first).mp t.second
    have u := nk.spec.weak.mp t.first
    apply Seq.gen 5 _ (noFive h)
    apply Seq.intro
    exact Seq.pair (u.spec.weak.mp Seq.top) (a.spec.weak.mp Seq.top)
  have n := ((Seq.mp.liftTree (proof _ (jointSlots h))).mp jb).mp jk
  have out : Seq Δ (result p) := by
    apply Seq.gen 0 _ (noZero p)
    apply Seq.intro
    exact (n.spec.weak.mp Seq.top).second
  exact out.intro.intro.proof

/-- Ordinary induction, including predicates using only slot 0. -/
def unrestricted (p : Formula) (h : Clear p) : Tree (principle p) := by
  let Δ := [step p,base p]
  have b : Seq Δ (base p) := Seq.top.weak
  have k : Seq Δ (step p) := Seq.top
  have f : Fresh 4 Δ := by simp [Fresh,Δ,step,base,occurs]
  have t : Seq Δ (onNaturals p) := Seq.gen 4 k.spec.weak.intro f
  exact (((Seq.mp.liftTree (guardedProof p h)).mp b).mp t).intro.intro.proof

end LTF.C.Hilbert.Induction
