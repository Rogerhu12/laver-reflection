import LTF.C.Distribution

/-! Set induction on the multiplication graph. Each nonunit has a
smaller realization after multiplication by any element. The descent
premise quantifies over realizations. The conclusion mentions no
height or choice of representatives. -/
namespace LTF.C.Hilbert.HeightInduction
open Formula
open Descent (edge H R I A)
open Stage (elt mul)

def good := 59
def member (i : Nat) := mem i good
def value := conj (mul 3 41 4) (conj (elt 4) (member 4))
def successors := all 41 (imp (elt 41) (ex 4 value))
def step := all 3 (imp (elt 3) (imp successors (member 3)))
def full := all 3 (imp (elt 3) (member 3))
def inductionOnSets := all good (imp (member I) (imp step full))
def bounds := conj Stage.total (conj (transitive A)
  (conj Stage.covered (Stage.allColumns Descent.drop)))

def datum (i x : Nat) := conj (elt x) (conj (neg (member x)) (edge H x i))
def bad (i : Nat) := ex 3 (datum i 3)
def existsBad := ex 0 (conj (mem 0 A) (bad 0))
def minimal := conj (conj (mem 1 A) (bad 1)) (all 2 (imp (mem 2 1) (neg (bad 2))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def least : Tree (imp (transitive A) (imp existsBad (ex 1 minimal))) := by
  let m := bad 0
  let q := all m.domain (imp (transitive m.domain) (imp m.inhabited m.firstIn))
  have d : Tree q := Tree.omitBind q q.bound
    (transitiveMinimumProof m ⟨by decide,by decide,by decide,by decide,by decide⟩)
  have f : Seq [] q := ⟨d⟩
  exact (f.inst A (by decide)).proof

private def ctx := [datum 1 3,minimal,step,member I,bounds]
private def nextColumn := conj (Stage.column 41) Descent.drop
private def ctxY := nextColumn :: elt 41 :: ctx

private def nonunit : Seq ctx (neg (eq 3 I)) := by
  have d : Seq ctx (datum 1 3) := Seq.top
  have u : Seq ctx (member I) := Seq.top.weak.weak.weak
  apply Seq.deny u.weak
  have e : Seq (eq 3 I::ctx) (eq 3 I) := Seq.top
  exact eqMove e d.second.first.weak (by decide)

private def productType : Seq ctxY (imp (mul 3 41 4) (elt 4)) := by
  have b : Seq ctxY bounds := Seq.top.weak.weak.weak.weak.weak.weak
  have x : Seq ctxY (datum 1 3) := Seq.top.weak.weak
  have y : Seq ctxY (elt 41) := Seq.top.weak
  have d := ((Seq.mp.liftTree Distribution.outputs).mp b.first).second
  have k : Seq ctxY (imp (conj (elt 3) (elt 41))
      (all 49 (imp (mul 3 41 49) (elt 49)))) :=
    (d.inst 3 (by decide)).inst 41 (by decide)
  exact (k.mp (Seq.pair x.first y)).inst 4 (by decide)

/-- A counterexample at the new product would realize a strictly smaller
bad height. No comparison of different representatives is needed. -/
private def fromMove : Seq (Descent.move::ctxY) (ex 4 value) := by
  let Γ := Descent.move::ctxY
  have m : Seq Γ Descent.move := Seq.top
  have s : Seq Γ nextColumn := Seq.top.weak
  have x : Seq Γ (datum 1 3) := Seq.top.weak.weak.weak
  have n : Seq Γ minimal := Seq.top.weak.weak.weak.weak
  have c : Seq Γ (imp (elt 3) (all 43 (iff (edge R 3 43) (mul 3 41 43)))) :=
    s.first.inst 3 (by decide)
  have d : Seq Γ (iff (edge R 3 4) (mul 3 41 4)) := (c.mp x.first).inst 4 (by decide)
  have u := d.first.mp m.second.first
  have v := productType.weak.mp u
  have ok : Seq Γ (member 4) := by
    have test : Seq (neg (member 4)::Γ) (datum 2 4) :=
      Seq.pair v.weak (Seq.pair Seq.top m.second.second.weak)
    have wrong : Seq (neg (member 4)::Γ) (bad 2) := by
      apply Seq.deny test.weak
      have z : Seq (all 3 (neg (datum 2 3))::neg (member 4)::Γ)
          (all 3 (neg (datum 2 3))) := Seq.top
      exact z.inst 4 (by decide)
    exact Seq.raa wrong (n.second.spec.mp m.first).weak
  exact Seq.witness 4 (Seq.pair u (Seq.pair v ok))

private def descend : Seq ctxY (ex 4 value) := by
  have s : Seq ctxY nextColumn := Seq.top
  have x : Seq ctxY (datum 1 3) := Seq.top.weak.weak
  have n : Seq ctxY minimal := Seq.top.weak.weak.weak
  have z := s.second.spec.spec.mp
    (Seq.pair n.first.first (Seq.pair nonunit.weak.weak x.second.second))
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  have p : Seq (ex 4 Descent.move::ctxY) (ex 4 Descent.move) := Seq.top
  exact Seq.obtainEx p (fromMove.intro.weak.weak.mp Seq.top)
    (fresh (by decide)) (by decide)

private def allNext : Seq ctx successors := by
  have b : Seq ctx bounds := Seq.top.weak.weak.weak.weak
  apply Seq.gen 41 _ (fresh (by decide))
  apply Seq.intro
  have z : Seq (elt 41::ctx) (ex R (ex Height.segments nextColumn)) :=
    b.second.second.second.spec.weak.mp Seq.top
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  have w : Seq (ex Height.segments nextColumn::elt 41::ctx)
      (ex Height.segments nextColumn) := Seq.top
  exact Seq.obtainEx w (descend.intro.weak.weak.mp Seq.top)
    (fresh (by decide)) (by decide)

private def excludes : Seq [step,member I,bounds] (neg existsBad) := by
  let Γ := [step,member I,bounds]
  have s : Seq ctx step := Seq.top.weak.weak
  have x : Seq ctx (datum 1 3) := Seq.top
  have k := (s.spec.mp x.first).mp allNext
  have impossible : Seq Γ (all 1 (neg minimal)) := by
    apply Seq.gen 1 _ (fresh (by decide))
    have h : Seq (minimal::Γ) minimal := Seq.top
    exact Seq.deny (Seq.gen 3 (Seq.deny k x.second.first) (fresh (by decide))) h.first.second
  have b : Seq Γ bounds := Seq.top.weak.weak
  have t := (Seq.mp.liftTree least).mp b.second.first
  exact Seq.deny impossible.weak (t.weak.mp Seq.top)

def derive : Tree (imp bounds inductionOnSets) := by
  let Γ := [step,member I,bounds]
  have b : Seq Γ bounds := Seq.top.weak.weak
  have allGood : Seq Γ full := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    let Δ := neg (member 3)::elt 3::Γ
    have x : Seq Δ (elt 3) := Seq.top.weak
    have d : Seq Δ (imp (elt 3) (ex 0 (conj (mem 0 A) (edge H 3 0)))) :=
      b.second.second.first.weak.weak.inst 3 (by decide)
    have badHere : Seq Δ existsBad := by
      apply Seq.obtainEx (d.mp x) _ (fresh (by decide)) (by decide)
      exact Seq.witness 0 (Seq.pair Seq.top.first
        (Seq.witness 3 (Seq.pair x.weak (Seq.pair Seq.top.weak Seq.top.second))))
    exact Seq.raa badHere excludes.weak.weak
  exact (Seq.gen good allGood.intro.intro (fresh (by decide))).intro.proof

def closedInduction : Tree (closed (imp bounds inductionOnSets)) := Tree.bindAll derive
end LTF.C.Hilbert.HeightInduction
