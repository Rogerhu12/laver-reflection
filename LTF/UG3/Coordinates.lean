import LTF.UG3.ThreeTruth
import LTF.UG3.Update
import LTF.C.LevelQuery

/-! Assignment calculations independent of arity. The names in the
    object language of the Tarski clauses are arbitrary members of 6.
    At the level of a proof, only the free coordinates of the matrix
    currently being read have to be tracked. -/
namespace LTF.UG3.Coordinates
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
open Three (off switched each fresh alpha)
set_option maxRecDepth 8192

private def ceiling : Formula → Nat
  | eq _ _ | mem _ _ => 0
  | neg p => ceiling p
  | imp p q => max (ceiling p) (ceiling q)
  | all i p => max (i+1) (ceiling p)

private theorem allowedAbove (p : Formula) (i j : Nat) (h : ceiling p ≤ j) :
    p.allowed i j = true := by
  induction p with
  | eq | mem => rfl
  | neg p ih => exact ih h
  | imp p q hp hq =>
    simp only [ceiling] at h
    exact Bool.and_eq_true_iff.mpr ⟨hp (by omega),hq (by omega)⟩
  | all x p ih =>
    simp only [ceiling] at h
    have d : x+1 ≤ j ∧ ceiling p ≤ j := by omega
    have n : x ≠ j := by omega
    simp [allowed,n,ih d.2]

variable {Γ : List Formula} {s i j : Nat} {p q : Formula}
    {slots vals : Nat → Nat}

abbrev Assigned (Γ : List Formula) (s : Nat) (slots vals : Nat → Nat) (p : Formula) :=
  ∀ j, p.occurs j = true → Seq Γ (query s (slots j) (vals j))

def weaken (a : Assigned Γ s slots vals p) : Assigned (q::Γ) s slots vals p :=
  fun j hj => (a j hj).weak

def left (a : Assigned Γ s slots vals (imp p q)) : Assigned Γ s slots vals p :=
  fun j hj => a j (by simp [occurs,hj])

def right (a : Assigned Γ s slots vals (imp p q)) : Assigned Γ s slots vals q :=
  fun j hj => a j (by simp [occurs,hj])

def replace (vals : Nat → Nat) (i x : Nat) (j : Nat) := if i = j then x else vals j

private def atOff {k a x : Nat} (d : Seq Γ (off k 10 11))
    (hk : 80 ≤ k) (ha : 80 ≤ a) (hx : 20 ≤ x)
    (n : Seq Γ (neg (eq a k))) (t : Seq Γ (query 10 a x)) : Seq Γ (query 11 a x) := by
  let test := imp (conj (neg (eq 70 k)) (query 10 70 71)) (query 11 70 71)
  have h : k ≠ 70 := by omega
  have g : k ≠ 71 := by omega
  have b : a ≠ 71 := by omega
  have u : Seq Γ (all 71 (imp (conj (neg (eq a k)) (query 10 a 71)) (query 11 a 71))) := by
    have z := d.inst a (allowedAbove (all 71 test) 70 a (by
      change 72 ≤ a
      omega))
    change Seq Γ (all 71 (imp (conj (neg (eq a (if k = 70 then a else k))) (query 10 a 71))
      (query 11 a 71))) at z
    simpa only [if_neg h] using z
  let body := imp (conj (neg (eq a k)) (query 10 a 71)) (query 11 a 71)
  have y := u.inst x (allowedAbove body 71 x (by
    change 20 ≤ x
    omega))
  let c := if a = 71 then x else a
  change Seq Γ (imp (conj (neg (eq c (if k = 71 then x else k))) (query 10 c x))
    (query 11 c x)) at y
  have z : Seq Γ (imp (conj (neg (eq a k)) (query 10 a x)) (query 11 a x)) := by
    simpa only [c,if_neg b,if_neg g] using y
  exact z.mp (Seq.pair n t)

/-- A shadowed variable needs no old entry. Every other free occurrence
    is transported with the actual agreement-off-one clause. -/
def reassign {x : Nat} (a : Assigned Γ 10 slots vals (all i p))
    (d : Seq Γ (off (slots i) 10 11)) (t : Seq Γ (query 11 (slots i) x))
    (hs : ∀ j, 80 ≤ slots j) (hv : ∀ j, 20 ≤ vals j)
    (apart : ∀ j, (all i p).occurs j = true → Seq Γ (neg (eq (slots j) (slots i)))) :
    Assigned Γ 11 slots (replace vals i x) p := by
  intro j hj
  by_cases e : i = j
  · subst j
    simpa [replace] using t
  · have old : (all i p).occurs j = true := by simp [occurs,Ne.symm e,hj]
    have y := atOff d (hs i) (hs j) (hv j) (apart j old) (a j old)
    simpa only [replace,if_neg e] using y

def branch (v k : Nat) := conj (maps 11 6 v)
  (conj (off k 10 11) (query 11 k 56))
def updateAt (v k : Nat) := imp (conj (maps 10 6 v) (conj (mem k 6) (mem 56 v)))
  (ex 11 (branch v k))
def valueAt (v k : Nat) := imp (mem k 6) (imp (maps 11 6 v)
  (ex 56 (conj (mem 56 v) (query 11 k 56))))

private def updateBase : Tree (all 60 (all 61 (updateAt 60 61))) := by
  have t : Seq [] (all 45 (all 3 (all 20 (all 31 (imp
      (conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3)))
      (ex 46 (conj (maps 46 6 3) (conj (off 20 45 46) (query 46 20 31))))))))) :=
    ⟨.generalize 45 (.generalize 3 (.generalize 20 (.generalize 31 Four.update)))⟩
  let body := all 60 (all 61 (all 62 (imp
    (conj (maps 10 6 60) (conj (mem 61 6) (mem 62 60)))
    (ex 11 (conj (maps 11 6 60) (conj (off 61 10 11) (query 11 61 62)))))))
  have d : Seq [] body := alpha (t.inst 10 (by decide)) (by decide)
  have z : Seq [] (updateAt 60 61) := d.spec.spec.inst 56 (by decide)
  exact .generalize 60 (.generalize 61 z.proof)

private def valueBase : Tree (all 60 (all 61 (valueAt 60 61))) := by
  let Γ := [maps 11 6 60,mem 61 6]
  have m : Seq Γ (maps 11 6 60) := Seq.top
  have t : Seq Γ (imp (mem 61 6) (ex 37 ((LevelQuery.unique 11).change 36 61))) :=
    m.first.second.inst 61 (by decide)
  have r : Seq Γ (imp (query 11 61 37) (mem 37 60)) :=
    (m.second.inst 61 (by decide)).inst 37 (by decide)
  have e : Seq Γ (ex 37 (conj (mem 37 60) (query 11 61 37))) := by
    apply Seq.obtainEx (t.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (Seq.pair (r.weak.mp Seq.top.first) Seq.top.first)
  have w : Seq Γ (ex 56 (conj (mem 56 60) (query 11 61 56))) := alpha e (by decide)
  exact .generalize 60 (.generalize 61 w.intro.intro.proof)

def source {k : Nat} (h : 80 ≤ k) : Tree (conj (updateAt 3 k) (valueAt 3 k)) := by
  have u : Seq [] (all 61 (updateAt 3 61)) := (Seq.mp.liftTree updateBase).inst 3 (by decide)
  have t : Seq [] (all 61 (valueAt 3 61)) := (Seq.mp.liftTree valueBase).inst 3 (by decide)
  have a : Seq [] (updateAt 3 k) :=
    u.inst k (allowedAbove _ 61 k (Nat.le_trans (by decide) h))
  have b : Seq [] (valueAt 3 k) :=
    t.inst k (allowedAbove _ 61 k (Nat.le_trans (by decide) h))
  exact (Seq.pair a b).proof

def target {k : Nat} (h : 80 ≤ k) : Tree (conj (updateAt 4 k) (valueAt 4 k)) := by
  have u : Seq [] (all 61 (updateAt 4 61)) := (Seq.mp.liftTree updateBase).inst 4 (by decide)
  have t : Seq [] (all 61 (valueAt 4 61)) := (Seq.mp.liftTree valueBase).inst 4 (by decide)
  have a : Seq [] (updateAt 4 k) :=
    u.inst k (allowedAbove _ 61 k (Nat.le_trans (by decide) h))
  have b : Seq [] (valueAt 4 k) :=
    t.inst k (allowedAbove _ 61 k (Nat.le_trans (by decide) h))
  exact (Seq.pair a b).proof

/-- Quantifier step without a fixed table of slot numbers. The body is
    tested once, with the value named by 56 at the switched coordinate.
    To read a universal truth, introduce that very value by an update.
    In the opposite direction, obtain it from the total assignment. -/
def universal {v r k c : Nat} (data : Seq Γ (conj (updateAt v k) (valueAt v k)))
    (m : Seq Γ (maps 10 6 v)) (a : Seq Γ (mem k 6))
    (body : Seq (branch v k::Γ) (iff (query r c 11) p))
    (ft : Fresh 11 Γ) (fx : Fresh 56 Γ)
    (f0 : p.occurs 11 = false)
    (f1 : (mem 56 v).occurs 11 = false)
    (f2 : (each v r 10 k c).occurs 56 = false)
    (f3 : (switched v k 10 11).occurs 56 = false)
    (f4 : (query r c 11).occurs 56 = false) :
    Seq Γ (iff (each v r 10 k c) (all 56 (imp (mem 56 v) p))) := by
  let l := each v r 10 k c
  let u := all 56 (imp (mem 56 v) p)
  let Δ := mem 56 v::l::Γ
  let Ω := switched v k 10 11::u::Γ
  have x : Seq Δ l := Seq.top.weak
  have y : Seq Ω u := Seq.top.weak
  have d : Seq Δ p := by
    have e : Seq Δ (ex 11 (branch v k)) :=
      data.first.weak.weak.mp (Seq.pair m.weak.weak (Seq.pair a.weak.weak Seq.top))
    apply Seq.obtainEx e _ ((ft.cons (by simp [l,each,occurs])).cons f1) f0
    have z : Seq (branch v k::Δ) (branch v k) := Seq.top
    have test := x.spec.weak.mp (Seq.pair z.first z.second.first)
    exact (body.first.intro.weak.weak.weak.mp z).mp test
  have g : Seq Ω (query r c 11) := by
    have h : Seq Ω (switched v k 10 11) := Seq.top
    have e := (data.second.mp a).weak.weak.mp h.first
    apply Seq.obtainEx e _ ((fx.cons (by simp [u,occurs])).cons f3) f4
    let w := conj (mem 56 v) (query 11 k 56)
    have z : Seq (w::Ω) w := Seq.top
    have b : Seq (w::Ω) (branch v k) := Seq.pair h.first.weak (Seq.pair h.second.weak z.second)
    exact (body.second.intro.weak.weak.weak.mp b).mp (y.spec.weak.mp z.first)
  have f5 : u.occurs 11 = false := by
    simp [u,occurs,f0]
    simpa [occurs] using f1
  exact Seq.pair (Seq.gen 56 d.intro (fx.cons f2)).intro
    (Seq.gen 11 g.intro (ft.cons f5)).intro

end LTF.UG3.Coordinates
