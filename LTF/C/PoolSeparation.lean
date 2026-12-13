import LTF.C.RankTable

/-!
# Bounded separation of candidate representatives

An upper bound for the elements of candidate graphs is obtained by
pairing and union. It covers the actual graph 5 even if it has entries
outside its prescribed domain. The exact filter uses totality on D and
a further pure formula with graph slot 0. The latter can express stricter
eligibility criteria. The broad instance retains all the bounded total
graphs. Neither instance asserts interpolation for arbitrary total maps.
-/
namespace LTF.C.Hilbert.PoolSeparation
open Formula
open Height (D pool)
open RankRule (sub)
open Coordinate (total)
open EntryCanon (query)
open TraceIdentity (exactGraph)
open Descent (edge)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def input := conj (LevelQuery.cells D) (total 5 D)
def bounds := conj (sub D 63) (conj (sub 4 63) (sub 5 63))
def broadLaw := all 0 (iff (mem 0 pool) (conj (sub 0 63) (total 0 D)))
def result := ex 63 (ex pool (conj bounds (conj broadLaw RankTable.admissible)))

private def pair := Restriction.unordered 58 60 61 59
private def cup := all 16 (iff (mem 16 62) (ex 17 (conj (mem 17 58) (mem 16 17))))

private def component : Tree (all 17 (imp cup (imp (mem 17 58) (sub 17 62)))) := by
  let Γ := [mem 17 58,cup]
  have h : Seq Γ cup := Seq.top.weak
  have a : Seq Γ (mem 17 58) := Seq.top
  have b : Seq Γ (imp (mem 16 17) (mem 16 62)) :=
    Seq.intro (h.spec.second.weak.mp (Seq.witness 17 (Seq.pair a.weak Seq.top)))
  exact Tree.generalize 17 (Seq.gen 16 b (fr (by decide))).intro.intro.proof

private def binary : Tree (all 60 (all 61 (ex 62 (conj (sub 60 62) (sub 61 62))))) := by
  have p : Seq [] (ex 58 pair) :=
    Alpha.convert (((Seq.ax .pair).inst 60 (by decide)).inst 61 (by decide)) (by decide)
  have u : Seq [pair] (ex 62 cup) :=
    Alpha.convert ((Seq.ax .union).inst 58 (by decide)) (by decide)
  have t : Seq [] (ex 62 (conj (sub 60 62) (sub 61 62))) := by
    apply Seq.obtainEx p _ (fr (by decide)) (by decide)
    apply Seq.obtainEx u _ (fr (by decide)) (by decide)
    let Γ := [cup,pair]
    have k : Seq Γ cup := Seq.top
    have h : Seq Γ pair := Seq.top.weak
    have a : Seq Γ (mem 60 58) := (h.inst 60 (by decide)).second.mp
      (Seq.intro (Seq.boom (Seq.ax (.refl 60)) Seq.top))
    have b : Seq Γ (mem 61 58) :=
      (h.inst 61 (by decide)).second.mp (Seq.intro (Seq.ax (.refl 61)))
    have l : Seq Γ (sub 60 62) :=
      (((Seq.mp.liftTree component).inst 60 (by decide)).mp k).mp a
    have r : Seq Γ (sub 61 62) :=
      (((Seq.mp.liftTree component).inst 61 (by decide)).mp k).mp b
    exact Seq.witness 62 (Seq.pair l r)
  exact Tree.generalize 60 (Tree.generalize 61 t.proof)

private def compose {Γ : List Formula} {i j k : Nat}
    (l : Seq Γ (sub i j)) (r : Seq Γ (sub j k)) (h : Fresh 16 Γ) : Seq Γ (sub i k) :=
  Seq.gen 16 (Seq.intro (r.spec.weak.mp (l.spec.weak.mp Seq.top))) h

def envelope : Tree (ex 63 bounds) := by
  let a := conj (sub D 59) (sub 4 59)
  let b := conj (sub 59 63) (sub 5 63)
  have p : Seq [] (ex 59 a) := Alpha.convert
    (((Seq.mp.liftTree binary).inst D (by decide)).inst 4 (by decide)) (by decide)
  have q : Seq [a] (ex 63 b) := Alpha.convert
    (((Seq.mp.liftTree binary).inst 59 (by decide)).inst 5 (by decide)) (by decide)
  have t : Seq [] (ex 63 bounds) := by
    apply Seq.obtainEx p _ (fr (by decide)) (by decide)
    apply Seq.obtainEx q _ (fr (by decide)) (by decide)
    have l : Seq [b,a] a := Seq.top.weak
    have r : Seq [b,a] b := Seq.top
    exact Seq.witness 63 (Seq.pair (compose l.first r.first (fr (by decide)))
      (Seq.pair (compose l.second r.first (fr (by decide))) r.second))
  exact t.proof

-- The clean trace lemma needs only the cell closure of D. The segment
-- parameter can be instantiated by the empty relation and discarded.
private def emptyBound : Tree (ex Height.segments TraceProduct.bounded) := by
  let n := all 7 (neg (mem 7 Height.segments))
  have e : Seq [] (ex Height.segments n) := Alpha.convert (Seq.ax .empty) (by decide)
  have d : Seq [] (ex Height.segments TraceProduct.bounded) := by
    apply Seq.obtainEx e _ (fr (by decide)) (by decide)
    apply Seq.witness Height.segments
    apply Seq.gen 15 _ (fr (by decide))
    apply Seq.gen 17 _ (fr (by decide))
    apply Seq.intro
    let Γ := [edge Height.segments 15 17,n]
    have h : Seq Γ n := Seq.top.weak
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
    exact Seq.boom Seq.top.first h.spec.weak
  exact d.proof

private def inside : Tree (imp (LevelQuery.cells D)
    (imp (Height.clean 47) (sub 47 D))) := by
  let Γ := [Height.clean 47,LevelQuery.cells D]
  have h : Seq Γ (LevelQuery.cells D) := Seq.top.weak
  have a : Seq Γ (sub 47 D) := by
    apply Seq.obtainEx (Seq.mp.liftTree emptyBound) _ (fr (by decide)) (by decide)
    have s : Seq (TraceProduct.bounded::Γ) TraceProduct.domainFacts :=
      Seq.pair h.weak Seq.top
    have b := ((Seq.mp.liftTree TraceProduct.subset).mp s).mp Seq.top.weak
    exact Seq.gen 16 (b.inst 16 (by decide)) (fr (by decide))
  exact a.intro.intro.proof

private def canonical : Tree (all 39 (iff (query 47 36 39) (edge 47 36 39))) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have t : Seq [] (iff (query 47 36 39) (edge 47 36 39)) :=
    (((Seq.mp.liftTree u).inst 47 (by decide)).inst 36 (by decide)).inst 39 (by decide)
  exact Tree.generalize 39 t.proof

private def idTotal : Tree (imp (exactGraph 47) (total 47 D)) := by
  let Γ := [mem 36 D,exactGraph 47]
  have x : Seq Γ (mem 36 D) := Seq.top
  have h : Seq Γ (exactGraph 47) := Seq.top.weak
  have r := h.second.inst 36 (by decide)
  have a : Seq Γ (edge 47 36 36) :=
    (r.inst 36 (by decide)).second.mp (Seq.pair x (Seq.ax (.refl 36)))
  have b : Seq Γ (query 47 36 36) :=
    ((Seq.mp.liftTree canonical).inst 36 (by decide)).second.mp a
  have c : Seq Γ (imp (query 47 36 38) (eq 38 36)) := by
    have t : Seq Γ (iff (query 47 36 38) (edge 47 36 38)) :=
      (Seq.mp.liftTree canonical).inst 38 (by decide)
    exact Seq.intro ((r.inst 38 (by decide)).first.weak.mp (t.first.weak.mp Seq.top)).second
  have d : Seq Γ (all 38 (imp (query 47 36 38) (eq 36 38))) := by
    apply Seq.gen 38 _ (fr (by decide))
    apply Seq.intro
    let p := eq 36 38
    have s := (Seq.ax (.eqChange 38 36 (neg p) rfl)).mp (c.weak.mp Seq.top)
    exact ((Seq.ax (.classic (eq 36 36) p)).mp s).mp (Seq.ax (.refl 36))
  let n := all 37 (neg (conj (query 47 36 37)
    (all 38 (imp (query 47 36 38) (eq 37 38)))))
  have z : Seq (n::Γ) n := Seq.top
  have y := Seq.deny (Seq.pair b d).weak (z.inst 36 (by decide))
  exact (Seq.gen 36 y.intro (fr (by decide))).intro.proof

/-- The two kinds of initial representative already meet the common
bound and totality requirements. Slot 47 stays clear of the uniqueness
binder 38 of Coordinate.total. -/
def candidates := conj (all 47 (imp (exactGraph 47) (conj (sub 47 63) (total 47 D))))
  (conj (sub 5 63) (total 5 D))

def start : Tree (imp input (imp bounds candidates)) := by
  let Γ := [bounds,input]
  have h : Seq Γ input := Seq.top.weak
  have b : Seq Γ bounds := Seq.top
  have d : Seq Γ (all 47 (imp (exactGraph 47) (conj (sub 47 63) (total 47 D)))) := by
    apply Seq.gen 47 _ (fr (by decide))
    apply Seq.intro
    have r : Seq (exactGraph 47::Γ) (exactGraph 47) := Seq.top
    have m := ((Seq.mp.liftTree inside).mp h.first.weak).mp r.first
    exact Seq.pair (compose m b.first.weak (fr (by decide)))
      ((Seq.mp.liftTree idTotal).mp r)
  exact (Seq.pair d (Seq.pair b.second.second h.second)).intro.intro.proof

def condition (p : Formula) := conj (total 0 D) p
def test (p : Formula) := iff (mem 0 pool) (conj (sub 0 63) (condition p))
def law (p : Formula) := all 0 (test p)
def admission (p : Formula) := conj
  (all 47 (imp (exactGraph 47) (p.change 0 47))) (p.change 0 5)
def output (p : Formula) :=
  conj bounds (conj (law p) (imp (admission p) RankTable.admissible))
def selected (p : Formula) := ex 63 (ex pool (output p))

def power := all 0 (iff (mem 0 64) (sub 0 63))
def matrix (p : Formula) :=
  all 0 (iff (mem 0 pool) (conj (mem 0 64) (condition p)))
def raw (p : Formula) := ex (condition p).subset (condition p).defining

/-- Decidable variable checks for an additional pure membership formula.
The graph is slot 0. Slot 29 (the pool) cannot be a parameter of p. -/
structure Names (p : Formula) : Prop where
  independent : p.occurs pool = false
  safe : (raw p).allowed (condition p).domain 64 = true
  rename : Alpha.check 2 ((raw p).change (condition p).domain 64)
    (ex pool (matrix p)) = true
  original : (test p).allowed 0 5 = true
  identity : (test p).allowed 0 47 = true
  clear : [admission p,law p,candidates].all (fun a => !a.occurs 47) = true
  hidden : (ex pool (output p)).occurs 64 = false

private def separate (p : Formula) (h : Names p) : Tree (ex pool (matrix p)) := by
  let m := condition p
  let t := all m.domain (raw p)
  have a : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation m))⟩
  exact Tree.mp (Alpha.sound 2 _ _ h.rename) (a.inst 64 h.safe).proof

private def identify (p : Formula) : Tree (imp power (imp (matrix p) (law p))) := by
  let Γ := [matrix p,power]
  have d : Seq Γ (matrix p) := Seq.top
  have u : Seq Γ power := Seq.top.weak
  have x : Seq Γ (imp (mem 0 pool) (conj (sub 0 63) (condition p))) := by
    apply Seq.intro
    have a := d.spec.first.weak.mp Seq.top
    exact Seq.pair (u.spec.first.weak.mp a.first) a.second
  have y : Seq Γ (imp (conj (sub 0 63) (condition p)) (mem 0 pool)) := by
    apply Seq.intro
    have a : Seq (conj (sub 0 63) (condition p)::Γ)
        (conj (sub 0 63) (condition p)) := Seq.top
    exact d.spec.second.weak.mp (Seq.pair (u.spec.second.weak.mp a.first) a.second)
  exact (Seq.gen 0 (Seq.pair x y)
    (by simp [Fresh,Γ,matrix,power,occurs])).intro.intro.proof

def members (p : Formula) : Tree (imp (law p)
    (all 0 (imp (mem 0 pool) (condition p)))) := by
  have d : Seq [law p] (law p) := Seq.top
  have a : Seq [law p] (imp (mem 0 pool) (condition p)) :=
    Seq.intro (d.spec.first.weak.mp Seq.top).second
  exact (Seq.gen 0 a (by simp [Fresh,law,occurs])).intro.proof

private def admitBoth (p : Formula) (n : Names p) :
    Tree (imp candidates (imp (law p) (imp (admission p) RankTable.admissible))) := by
  let Γ := [admission p,law p,candidates]
  have h : Seq Γ (admission p) := Seq.top
  have l : Seq Γ (law p) := Seq.top.weak
  have c : Seq Γ candidates := Seq.top.weak.weak
  have g : Seq Γ (iff (mem 5 pool)
      (conj (sub 5 63) (conj (total 5 D) (p.change 0 5)))) :=
    l.inst 5 n.original
  have a := g.second.mp (Seq.pair c.second.first (Seq.pair c.second.second h.second))
  have v : Seq Γ (iff (mem 47 pool)
      (conj (sub 47 63) (conj (total 47 D) (p.change 0 47)))) :=
    l.inst 47 n.identity
  have b : Seq Γ (all 47 (imp (exactGraph 47) (mem 47 pool))) := by
    apply Seq.gen 47 _ (fr n.clear)
    apply Seq.intro
    have w := c.first.spec.weak.mp Seq.top
    exact v.second.weak.mp (Seq.pair w.first
      (Seq.pair w.second (h.first.spec.weak.mp Seq.top)))
  have t : Seq Γ TraceIdentity.admitsIdentity :=
    (Seq.mp.liftTree (Alpha.sound 1 (all 47 (imp (exactGraph 47) (mem 47 pool)))
      TraceIdentity.admitsIdentity (by decide +kernel))).mp b
  exact (Seq.pair t a).intro.intro.intro.proof

def refinePool (p : Formula) (n : Names p) : Tree (imp input (selected p)) := by
  have u : Seq [bounds,input] (ex 64 power) :=
    Alpha.convert ((Seq.ax .power).inst 63 (by decide)) (by decide)
  have d : Seq [bounds,input] (ex pool (output p)) := by
    apply Seq.obtainEx u _ (fr (by decide)) n.hidden
    apply Seq.obtainEx (Seq.mp.liftTree (separate p n)) _
      (fr (by decide)) (by simp [ex,occurs])
    let Γ := [matrix p,power,bounds,input]
    have a : Seq Γ input := Seq.top.weak.weak.weak
    have b : Seq Γ bounds := Seq.top.weak.weak
    have k := ((Seq.mp.liftTree start).mp a).mp b
    have q : Seq Γ power := Seq.top.weak
    have l := ((Seq.mp.liftTree (identify p)).mp q).mp Seq.top
    have s := ((Seq.mp.liftTree (admitBoth p n)).mp k).mp l
    exact Seq.witness pool (Seq.pair b (Seq.pair l s))
  have t : Seq [input] (selected p) := by
    apply Seq.obtainEx (Seq.mp.liftTree envelope) _ (fr (by decide)) (by simp [selected,ex,occurs])
    exact Seq.witness 63 d
  exact t.intro.proof

private def plain := eq 0 0
private theorem plainNames : Names plain := by
  constructor <;> decide +kernel

private def plainAdmission : Tree (admission plain) := by
  have h : Seq [] (all 47 (imp (exactGraph 47) (eq 47 47))) :=
    Seq.gen 47 (Seq.intro (Seq.ax (.refl 47))) (fr (by decide))
  exact (Seq.pair h (Seq.ax (.refl 5))).proof

private def forget : Tree (imp (law plain) broadLaw) := by
  have h : Seq [law plain] (law plain) := Seq.top
  have a : Seq [law plain] (imp (mem 0 pool) (conj (sub 0 63) (total 0 D))) := by
    apply Seq.intro
    have d := h.spec.first.weak.mp Seq.top
    exact Seq.pair d.first d.second.first
  let v := conj (sub 0 63) (total 0 D)
  have b : Seq [law plain] (imp v (mem 0 pool)) := by
    apply Seq.intro
    have t : Seq [v,law plain] v := Seq.top
    exact h.spec.second.weak.mp (Seq.pair t.first (Seq.pair t.second (Seq.ax (.refl 0))))
  exact (Seq.gen 0 (Seq.pair a b) (fr (by decide))).intro.proof

/-- The broad instance supplies both inputs of RankTable.admissible. -/
def derive : Tree (imp input result) := by
  have d : Seq [input] (selected plain) :=
    (Seq.mp.liftTree (refinePool plain plainNames)).mp Seq.top
  have a : Seq [input] result := by
    apply Seq.obtainEx d _ (fr (by decide)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide +kernel)
    let Γ := [output plain,ex pool (output plain),input]
    have w : Seq Γ (output plain) := Seq.top
    have b := (Seq.mp.liftTree forget).mp w.second.first
    have c := w.second.second.mp (Seq.mp.liftTree plainAdmission)
    exact Seq.witness 63 (Seq.witness pool (Seq.pair w.first (Seq.pair b c)))
  exact a.intro.proof

def tape : Checked (imp input result) := compile derive
def filteredTape (p : Formula) (n : Names p) : Checked (imp input (selected p)) :=
  compile (refinePool p n)

#check tape
#print axioms tape
#check filteredTape
#print axioms filteredTape
end LTF.C.Hilbert.PoolSeparation
