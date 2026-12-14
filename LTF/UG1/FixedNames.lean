import LTF.UG1.FixedQuant
import LTF.U1.Adjunction

/-! A fixed finite stock of internal names obtained by iterating ordinary
set successor. The distinctness proof uses Foundation at each step. -/
namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open LTF.UG1.Limit (updated off node law fresh witnessAt)
set_option maxRecDepth 16384

variable {Γ : List Formula} {i j : Nat} {ns : List Nat}

private def allMapped (f : Nat → Formula) :
    (vs : List Nat) → (∀ n, n ∈ vs → Seq Γ (f n)) → Seq Γ (forms (vs.map f))
  | [], _ => Seq.ax (.refl 60)
  | n::vs, h => Seq.pair (h n List.mem_cons_self)
      (allMapped f vs fun x m => h x (List.mem_cons_of_mem _ m))

private def noLoop (i : Nat) : Seq Γ (neg (mem i i)) :=
  (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst i rfl

private def lt (d : Seq Γ (mem i j)) : Seq Γ (neg (eq i j)) := by
  have k : Seq (eq i j::Γ) (mem j j) := by
    have e : Seq (eq i j::Γ) (eq i j) := Seq.top
    have x := eqMove e d.weak rfl
    simpa [change] using x
  exact Seq.deny k (noLoop j)

private def gt (d : Seq Γ (mem i j)) : Seq Γ (neg (eq j i)) := by
  have k : Seq (eq j i::Γ) (mem i i) := by
    have e : Seq (eq j i::Γ) (eq j i) := Seq.top
    have x := eqMove e d.weak rfl
    simpa [change] using x
  exact Seq.deny k (noLoop i)

private def old (d : Seq Γ (facts ns i)) (m : j ∈ ns) : Seq Γ (mem j i) :=
  choose _ _ d.first (List.mem_map.mpr ⟨j,m,rfl⟩)

private def distinct (d : Seq Γ (facts ns i)) (a b : Nat)
    (ha : a ∈ i::ns) (hb : b ∈ i::ns) (e : a ≠ b) : Seq Γ (neg (eq a b)) := by
  by_cases x : a = i
  · subst a
    exact gt (old d ((List.mem_cons.mp hb).resolve_left (Ne.symm e)))
  by_cases y : b = i
  · subst b
    exact lt (old d ((List.mem_cons.mp ha).resolve_left e))
  have k : Seq Γ (apart ns a) :=
    choose _ _ d.second (List.mem_map.mpr ⟨a,(List.mem_cons.mp ha).resolve_left x,rfl⟩)
  exact choose _ _ k (List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨(List.mem_cons.mp hb).resolve_left y,by simp [e]⟩,rfl⟩)

private def nextFacts (d : Seq Γ (facts ns i)) (s : Seq Γ (succAt i j))
    (a : i ≠ 7) (b : j ≠ 7) : Seq Γ (facts (i::ns) j) := by
  apply Seq.pair
  · apply allMapped
    intro n h
    have k : Seq Γ (iff (mem n j) (imp (neg (mem n i)) (eq n i))) := by
      have x := s.inst n (by simp [Formula.iff,conj,allowed])
      simpa [change,Formula.iff,conj,a,b] using x
    apply k.second.mp
    by_cases e : n = i
    · subst n
      exact Seq.intro (Seq.ax (.refl i))
    · exact Seq.intro (Seq.boom (old d ((List.mem_cons.mp h).resolve_left e)).weak Seq.top)
  · apply allMapped
    intro x hx
    apply allMapped
    intro y hy
    exact distinct d x y hx (List.mem_filter.mp hy).1
      (by simpa using (List.mem_filter.mp hy).2)

private def successor : Tree (all 60 (ex 65 (succAt 60 65))) := by
  have a : Seq [] (ex 65 (Junk.add 60 60 65)) :=
    (Seq.mp.liftTree Junk.adjoin).spec.inst 60 (by decide +kernel)
  let p := Junk.add 60 60 65
  have h : Seq [p] p := Seq.top
  have k : Seq [p] (conj (imp (mem 7 60) (mem 7 65))
      (imp (mem 7 65) (imp (neg (mem 7 60)) (eq 7 60)))) := h.second.inst 7 (by decide +kernel)
  have t : Seq [p] (imp (imp (neg (mem 7 60)) (eq 7 60)) (mem 7 65)) := by
    let Δ := [neg (mem 7 65),imp (neg (mem 7 60)) (eq 7 60),p]
    have n : Seq Δ (neg (mem 7 65)) := Seq.top
    have l : Seq Δ (imp (neg (mem 7 60)) (eq 7 60)) := Seq.top.weak
    have u := l.mp (Seq.deny (k.first.weak.weak.weak.mp Seq.top) n.weak)
    exact Seq.intro (Seq.raa h.first.weak.weak (eqMove u n rfl))
  have g := Seq.gen 7 (Seq.pair k.second t) (fresh (by decide +kernel))
  exact Tree.generalize 60 ((Stage.liftEx 65 g.intro.proof).mp a.proof)

private def nat (i : Nat) := Statement.inductiveAtZero.change 0 i
private def stage (i : Nat) (ns : List Nat) := conj (nat i) (facts ns i)
private def nextOK (i j : Nat) (ns : List Nat) :=
  decide (i ≠ 7) && decide (j ≠ 7) &&
  matchesAt [i] (all 60 (ex 65 (succAt 60 65))) (ex 65 (succAt i 65)) &&
  Alpha.check 72 (ex 65 (succAt i 65)) (ex j (succAt i j)) &&
  matchesAt [i] (Induction.step Statement.inductiveAtZero)
    (imp (nat i) (all 5 (imp (succAt i 5) (nat 5)))) &&
  matchesAt [j] (all 5 (imp (succAt i 5) (nat 5))) (imp (succAt i j) (nat j)) &&
  !(stage i ns).occurs j

private def advance (ok : nextOK i j ns = true) : Rule (stage i ns) (ex j (stage j (i::ns))) := by
  simp only [nextOK,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have h : Seq [stage i ns] (stage i ns) := Seq.top
  have a : Seq [stage i ns] (ex 65 (succAt i 65)) :=
    useAt [i] (Seq.mp.liftTree successor) ok.1.1.1.1.2
  have d : Seq [stage i ns] (ex j (succAt i j)) := Limit.rename a ok.1.1.1.2
  have u : Seq [stage i ns] (imp (nat i) (all 5 (imp (succAt i 5) (nat 5)))) :=
    useAt [i] (Seq.mp.liftTree Induction.natStep) ok.1.1.2
  have b : Seq [stage i ns] (imp (succAt i j) (nat j)) :=
    useAt [j] (u.mp h.first) ok.1.2
  have z : Seq [stage i ns] (ex j (stage j (i::ns))) := by
    apply Seq.obtainEx d _ (by simp [Fresh,ok.2]) (by simp [ex,occurs])
    exact Seq.witness j (Seq.pair (b.weak.mp Seq.top)
      (nextFacts h.second.weak Seq.top ok.1.1.1.1.1.1 ok.1.1.1.1.1.2))
  exact z.intro.proof

private def liftMany {p q : Formula} (d : Rule p q) :
    (vs : List Nat) → Rule (Height.block vs p) (Height.block vs q)
  | [] => d
  | i::vs => Stage.liftEx i (liftMany d vs)

private def start : Tree (ex 70 (stage 70 [])) := by
  have z : Seq [] (ex 70 (vacuous 70)) := Limit.fastRename (Seq.ax .empty) (by decide +kernel)
  have k : Seq [vacuous 70] (imp (vacuous 70) (nat 70)) :=
    (Seq.mp.liftTree Induction.natBase).inst 70 (by decide +kernel)
  have b : Seq [vacuous 70] (stage 70 []) :=
    Seq.pair (k.mp Seq.top) (Seq.pair (Seq.ax (.refl 60)) (Seq.ax (.refl 60)))
  exact (Stage.liftEx 70 b.intro.proof).mp z.proof

private theorem appendOne (vs : List Nat) (a : Nat) (p : Formula) :
    Height.block (vs ++ [a]) p = Height.block vs (ex a p) := by
  simp [Height.block,List.foldr_append]

private theorem checkedSteps :
    (List.range 25).all (fun k => nextOK (70+k) (70+k+1) (ords k)) = true := by
  decide +kernel

private def count : (n : Nat) → n ≤ 25 →
    Tree (Height.block (ords (n+1)).reverse (stage (70+n) (ords n)))
  | 0, _ => start
  | n+1, h => by
    have ok := List.all_eq_true.mp checkedSteps n (List.mem_range.mpr h)
    have u := (liftMany (advance ok) (ords (n+1)).reverse).mp (count n (Nat.le_of_succ_le h))
    rw [ords,List.reverse_cons,appendOne]
    exact u

def record := conj (Statement.inductiveAtZero.change 0 6) support
def stock := Height.block names.reverse (ex 6 record)

def getNames : Tree stock := by
  have t : Rule (stage 95 (ords 25)) (ex 6 record) :=
    advance (i := 95) (j := 6) (ns := ords 25) (by decide +kernel)
  exact (liftMany t names.reverse).mp (count 25 (by decide +kernel))

end LTF.UG1.Fixed
