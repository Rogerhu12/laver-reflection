import LTF.UG3.TupleN

/-! Transfer all fixed formulas, with no bound on the number of
    quantified variables or intervening assignments. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Three (natural pairs given)
open Slots (stages name)
open AtomicClause (num tested comparison agreement)

def premise := conj OpenB.elementary pairs
def quantified := all 6 (imp natural (ex 7 (ex 8 (ex 9 full))))
def resources := conj given quantified
def result (p : Formula) := iff (realize 3 1024 input p) (realize 4 1024 output p)

private def expose : Rule premise resources := by
  have h : Seq [premise] premise := Seq.top
  have m := ((Seq.mp.liftTree AtomicClause.derive).mp h.first).first
  have u : Seq [premise] tested := h.first.second
  have l := Stage.liftEx 7 (Stage.liftEx 8 (Stage.liftEx 9 data))
  have n : Rule natural num := Alpha.sound 56 _ _ (by decide)
  have d : Seq [natural,premise] natural := Seq.top
  have q := (Seq.mp.liftTree l).mp (u.spec.weak.mp ((Seq.mp.liftTree n).mp d))
  exact (Seq.pair (Seq.pair m h.second) (Seq.gen 6 q.intro (fresh (by decide +kernel)))).intro.proof

variable {Γ : List Formula} {p : Formula} {n c : Nat}

private theorem away (i : Nat) (l : i < 31 ∨ 44 < i) (h : 4 < i) :
    (result p).occurs i = false := by
  have a : ∀ j, i ≠ input j := fun j => by have := inputBounds j; omega
  have b : ∀ j, i ≠ output j := fun j => by have := outputBounds j; omega
  simp [result,iff,conj,occurs,absent p 1024 (by omega : i ≠ 3) a,
    absent p 1024 (by omega : i ≠ 4) b]

private def compare (t : Seq Γ agreement) (hc : 80 ≤ c) (m : Seq Γ (mem c 7)) :
    Seq Γ (iff (query 8 c 10) (query 9 c 11)) := by
  have h : Seq Γ (imp (mem c 7) (iff (query 8 c 10) (query 9 c 11))) :=
    t.inst c (by
      simp [iff,conj,allowed,queryOk 8 22 10 22 c (high hc),queryOk 9 22 11 22 c (high hc)])
  exact h.mp m

private def atCode (h : p.bound ≤ n) (ok : FourFree p) (d : Indices Γ n) (a : Distinct Γ n)
    (f : Seq Γ full) (l : Seq Γ lower) (u : Seq Γ upper) (w : Seq Γ agreement) :
    Seq Γ (result p) := by
  apply compileCode p h d
  intro Δ c e t
  have j := d.extend e
  have k : Distinct Δ n := fun r s x y g => e.use (a r s x y g)
  have l0 : State Δ n 3 8 10 :=
    ⟨laws3 (e.use f.second.first),changes3,j,k,by unfold Valid; decide,e.use l.first⟩
  have u0 : State Δ n 4 9 11 :=
    ⟨laws4 (e.use f.second.second.first),changes4,j,k,by unfold Valid; decide,e.use u.first⟩
  have src := decode p h (by decide : 3 < 1024) l0 (lowNames _) t (lowerAssigned ok (e.use l))
  have dst := decode p h (by decide : 4 < 1024) u0 (highNames _) t (upperAssigned ok (e.use u))
  exact link (Seq.pair src.second src.first) (link (compare (e.use w) t.high t.member) dst)

private def atTuple (h : p.bound ≤ n) (ok : FourFree p) (hn : 34 < n)
    (d : Indices Γ n) (a : Distinct Γ n) (f : Seq Γ full) (g : Seq Γ given)
    (fr : Fresh 10 Γ) (ft : Fresh 11 Γ) : Seq Γ (result p) := by
  have z := makeAxes hn d a
  have l := (Seq.mp.liftTree assign).mp (Seq.pair z ((Seq.mp.liftTree Three.inputs).mp g))
  apply Seq.obtainEx l _ fr (away _ (by decide) (by decide))
  have m : Seq (lower::Γ) lower := Seq.top
  have t := f.second.second.second.spec.weak.mp m.first
  apply Seq.obtainEx t _ (ft.cons (by decide)) (away _ (by decide) (by decide))
  have k : Seq (comparison::lower::Γ) comparison := Seq.top
  have u := (Seq.mp.liftTree transferValues).mp
    (Seq.pair g.weak.weak (Seq.pair z.weak.weak (Seq.pair m.weak k)))
  have e : Inclusion Γ (comparison::lower::Γ) := (add Γ lower).thenDo (add _ comparison)
  exact atCode h ok (d.extend e) (fun i j x y w => e.use (a i j x y w))
    f.weak.weak m.weak u k.second.second

private theorem lowFresh (n x : Nat) (h : x < 80) : Fresh x (stages n) := by
  induction n with
  | zero =>
    have e : x ≠ name 0 := by have := named 0; omega
    by_cases d : x = 7 <;> simp [Fresh,stages,vacuous,occurs,e,d]
  | succ n ih =>
    have e : x ≠ name n := by have := named n; omega
    have f : x ≠ name (n+1) := by have := named (n+1); omega
    apply ih.cons
    by_cases d : x = 7 <;> simp [succAt,iff,conj,occurs,e,f,d]

private def record (n : Nat) := conj natural (eq (name n) 6)
private def prepare (n : Nat) : Seq (stages n) (ex 6 (record n)) := by
  have h : Seq (all 6 (neg (record n))::stages n) (all 6 (neg (record n))) := Seq.top
  have k : name n ≠ 6 := by have := named n; omega
  have e : name n ≠ 3 := by have := named n; omega
  have f : name n ≠ 4 := by have := named n; omega
  have g : name n ≠ 5 := by have := named n; omega
  have j : name n ≠ 7 := by have := named n; omega
  have w : Seq (all 6 (neg (record n))::stages n)
      (neg (conj (Slots.natural (name n)) (eq (name n) (name n)))) := by
    have z := h.inst (name n) (by
      simp [record,natural,Statement.inductiveAtZero,Statement.successor,conj,iff,
        change,allowed,e.symm,f.symm,g.symm,j.symm])
    simpa [record,natural,Slots.natural,conj,change,k,Statement.inductiveAtZero,Statement.successor,iff] using z
  exact Seq.deny (Seq.pair (Slots.typed n).weak (Seq.ax (.refl _))) w

private def withData (h : p.bound ≤ n) (hn : 34 < n) (ok : FourFree p) :
    Seq (full::record n::resources::stages n) (result p) := by
  let Γ := full::record n::resources::stages n
  have f : Seq Γ full := Seq.top
  have d : Seq Γ (record n) := Seq.top.weak
  have g : Seq Γ resources := Seq.top.weak.weak
  have m : ∀ i, i < n → Seq Γ (mem (name i) 6) := by
    intro i hi
    have u : Seq Γ (mem (name i) (name n)) := (Slots.index hi).weak.weak.weak
    have e : name i ≠ name n := by unfold name; omega
    simpa [change,e] using eqMove d.second u rfl
  have a : Distinct Γ n := fun _ _ x y e => (Slots.apart x y e).weak.weak.weak
  have t : ∀ x, (x = 10 ∨ x = 11) → Fresh x Γ := by
    intro x hx
    have e : x ≠ name n := by have := named n; omega
    have y : Fresh x (resources::stages n) :=
      (lowFresh _ _ (by omega)).cons (by rcases hx with rfl|rfl <;> decide +kernel)
    have z : Fresh x (record n::resources::stages n) :=
      y.cons (by rcases hx with rfl|rfl <;> simp [record,conj,occurs,e,natural,Statement.inductiveAtZero,Statement.successor,change,iff])
    exact z.cons (by rcases hx with rfl|rfl <;> decide +kernel)
  exact atTuple h ok hn (makeIndices m f.first) a f g.first (t _ (Or.inl rfl)) (t _ (Or.inr rfl))

private def atLength (h : p.bound ≤ n) (hn : 34 < n) (ok : FourFree p) :
    Seq (stages n) (imp resources (result p)) := by
  let Γ := resources::stages n
  have r : Seq Γ resources := Seq.top
  apply Seq.intro
  apply Seq.obtainEx (prepare n).weak _ ((lowFresh n 6 (by decide)).cons (by decide +kernel))
    (away _ (by decide) (by decide))
  have t : Seq (record n::Γ) (record n) := Seq.top
  have w := r.second.spec.weak.mp t.first
  have free : ∀ x, (x = 7 ∨ x = 8 ∨ x = 9) → Fresh x (record n::Γ) := by
    intro x hx
    have e : x ≠ name n := by have := named n; omega
    have y : Fresh x Γ := (lowFresh n x (by omega)).cons
      (by rcases hx with rfl|rfl|rfl <;> decide +kernel)
    exact y.cons (by rcases hx with rfl|rfl|rfl <;>
      simp [record,conj,occurs,e,natural,Statement.inductiveAtZero,Statement.successor,change,iff])
  have j := Height.unpack [7,8,9] (withData h hn ok) (by
    apply List.all_eq_true.mpr
    intro i hi
    simp at hi
    apply List.all_eq_true.mpr
    intro b hb
    rcases List.mem_cons.mp hb with rfl|u
    · simpa using away (p := p) i (by omega) (by omega)
    · simpa using free i hi b u)
  exact j.intro.mp w

def transfer (p : Formula) (ok : FourFree p) :
    Rule (conj OpenB.elementary pairs) (iff (realize 3 1024 input p) (realize 4 1024 output p)) := by
  let n := max p.bound 35
  have t := atLength (show p.bound ≤ n by unfold n; omega) (by unfold n; omega) ok
  have h : ∀ i, (imp resources (result p)).occurs (name i) = false := by
    intro i
    have d : resources.bound ≤ name i := Nat.le_trans (by decide +kernel) (named i)
    have u := named i
    simp [occurs,outside d,away (p := p) (name i) (by omega) (by omega)]
  exact cut expose (Slots.discharge h n t)

end LTF.UG3.Arity
