import LTF.UG3.NodeTable

/-! Reading an atomic test on a total tuple. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinate (total name index unique single singleAt)

private def compareAt (s i j : Nat) := conj (query s 20 i) (conj (query s 21 j) (eq i j))

private def eqRead : Tree (all 50 (all 51 (all 52 (imp index (imp (total 50 6)
    (imp (name 50 51 52) (iff (equalReads 50 20 21) (eq 51 52)))))))) := by
  let Γ := [name 50 51 52,total 50 6,index]
  have h : Seq Γ (name 50 51 52) := Seq.top
  have i : Seq Γ index := Seq.top.weak.weak
  have d : Seq Γ (imp (total 50 6) (single 50 6)) :=
    (Seq.mp.liftTree unique).spec.inst 6 (by decide)
  have u := d.mp Seq.top.weak
  have a : Seq Γ (imp (mem 20 6) (singleAt 50 20)) := u.inst 20 (by decide)
  have b : Seq Γ (imp (mem 21 6) (singleAt 50 21)) := u.inst 21 (by decide)
  have x : Seq Γ (imp (query 50 20 45) (imp (query 50 20 51) (eq 45 51))) :=
    ((a.mp i.first).inst 45 (by decide)).inst 51 (by decide)
  have y : Seq Γ (imp (query 50 21 46) (imp (query 50 21 52) (eq 46 52))) :=
    ((b.mp i.second).inst 46 (by decide)).inst 52 (by decide)
  have f : Seq Γ (imp (equalReads 50 20 21) (eq 51 52)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Δ := compareAt 50 45 46 :: ex 46 (compareAt 50 45 46) :: equalReads 50 20 21 :: Γ
    have v : Seq Δ (compareAt 50 45 46) := Seq.top
    have e := (x.weak.weak.weak.mp v.first).mp h.first.weak.weak.weak
    have g := (y.weak.weak.weak.mp v.second.first).mp h.second.weak.weak.weak
    have m : Seq Δ (eq 51 46) := eqMove e v.second.second rfl
    exact eqMove g m rfl
  have r : Seq Γ (imp (eq 51 52) (equalReads 50 20 21)) := by
    apply Seq.intro
    let Δ := eq 51 52 :: Γ
    have v : Seq Δ (compareAt 50 51 52) := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    have w : Seq Δ (ex 46 (compareAt 50 51 46)) := by
      apply Seq.deny v.weak
      have n : Seq (all 46 (neg (compareAt 50 51 46))::Δ) (all 46 (neg (compareAt 50 51 46))) :=
        Seq.top
      exact n.inst 52 (by decide)
    apply Seq.deny w.weak
    have n : Seq (all 45 (neg (ex 46 (compareAt 50 45 46)))::Δ)
        (all 45 (neg (ex 46 (compareAt 50 45 46)))) := Seq.top
    exact n.inst 51 (by decide)
  exact Tree.generalize 50 (Tree.generalize 51 (Tree.generalize 52
    (Seq.pair f r).intro.intro.intro.proof))


theorem totalOk (s x y : Nat) (h : Valid y) : (total s 6).allowed x y = true := by
  have e : 36 ≠ y := by unfold Valid at h; omega
  have f : 37 ≠ y := by unfold Valid at h; omega
  have g : 38 ≠ y := by unfold Valid at h; omega
  simp [total,ex,conj,allowed,e,f,g,queryOk s 36 37 x y h,queryOk s 36 38 x y h]

theorem totalChange (s x y : Nat) (h : 60 ≤ x) :
    (total s 6).change x y = total (substAt x y s) 6 := by
  have h₀ : 20 ≤ x := by omega
  have e : 36 ≠ x := by omega
  have f : 37 ≠ x := by omega
  have g : 38 ≠ x := by omega
  have k : 6 ≠ x := by omega
  simp [total,ex,conj,change,e,f,g,k,queryChange s 36 37 x y h₀,queryChange s 36 38 x y h₀,substAt]

def equalAt : Template := fun s a b i j =>
  imp (conj (mem a 6) (mem b 6)) (imp (total s 6)
    (imp (conj (query s a i) (query s b j)) (iff (equalReads s a b) (eq i j))))

private def equalAtProof : Tree (calls equalAt) := by
  have u : Seq [] (all 50 (all 20 (all 21 (all 51 (all 52 (equalAt 50 20 21 51 52)))))) :=
    ⟨.generalize 50 (.generalize 20 (.generalize 21 eqRead.specSelf))⟩
  have w : Seq [] (calls equalAt) := alpha u (by decide +kernel)
  exact w.proof

private theorem equalAtUniform : Uniform equalAt := by
  intro s a b i j x y hx k h
  have h₀ : 20 ≤ x := by omega
  have u : 6 ≠ x := by omega
  have n45 : 45 ≠ x := by omega
  have m45 := h.away 45 (by decide) (by decide)
  have n46 : 46 ≠ x := by omega
  have m46 := h.away 46 (by decide) (by decide)
  constructor
  · simp [equalAt,equalReads,ex,iff,conj,allowed,totalOk s x y h,
      queryOk s a i x y h,queryOk s b j x y h,queryOk s a 45 x y h,queryOk s b 46 x y h,m45,m46]
  · simp [equalAt,equalReads,ex,iff,conj,change,totalChange s x y hx,
      queryChange s a i x y h₀,queryChange s b j x y h₀,
      queryChange s a 45 x y h₀,queryChange s b 46 x y h₀,n45,n46,substAt,u]

def equalAtTest {Γ : List Formula} {s a b i j : Nat}
    (hs : Valid s) (ha : Valid a) (hb : Valid b) (hi : Valid i) (hj : Valid j)
    (u : Seq Γ (mem a 6)) (v : Seq Γ (mem b 6)) (m : Seq Γ (total s 6))
    (p : Seq Γ (query s a i)) (q : Seq Γ (query s b j)) :
    Seq Γ (iff (equalReads s a b) (eq i j)) := by
  have w := invoke (Seq.mp.liftTree (Δ := Γ) equalAtProof) equalAtUniform hs ha hb hi hj
  exact ((w.mp (Seq.pair u v)).mp m).mp (Seq.pair p q)

def memberAt : Template := fun s a b i j =>
  imp (conj (mem a 6) (mem b 6)) (imp (total s 6)
    (imp (conj (query s a i) (query s b j)) (iff (Three.reads s a b) (mem i j))))

private def memberAtProof : Tree (calls memberAt) := by
  have u : Seq [] (all 50 (all 20 (all 21 (all 51 (all 52 (memberAt 50 20 21 51 52)))))) :=
    ⟨.generalize 50 (.generalize 20 (.generalize 21 Coordinate.read.specSelf))⟩
  have w : Seq [] (calls memberAt) := alpha u (by decide +kernel)
  exact w.proof

private theorem memberAtUniform : Uniform memberAt := by
  intro s a b i j x y hx k h
  have h₀ : 20 ≤ x := by omega
  have u : 6 ≠ x := by omega
  have n45 : 45 ≠ x := by omega
  have m45 := h.away 45 (by decide) (by decide)
  have n46 : 46 ≠ x := by omega
  have m46 := h.away 46 (by decide) (by decide)
  constructor
  · simp [memberAt,Three.reads,ex,iff,conj,allowed,totalOk s x y h,
      queryOk s a i x y h,queryOk s b j x y h,queryOk s a 45 x y h,queryOk s b 46 x y h,m45,m46]
  · simp [memberAt,Three.reads,ex,iff,conj,change,totalChange s x y hx,
      queryChange s a i x y h₀,queryChange s b j x y h₀,
      queryChange s a 45 x y h₀,queryChange s b 46 x y h₀,n45,n46,substAt,u]

def memberAtTest {Γ : List Formula} {s a b i j : Nat}
    (hs : Valid s) (ha : Valid a) (hb : Valid b) (hi : Valid i) (hj : Valid j)
    (u : Seq Γ (mem a 6)) (v : Seq Γ (mem b 6)) (m : Seq Γ (total s 6))
    (p : Seq Γ (query s a i)) (q : Seq Γ (query s b j)) :
    Seq Γ (iff (Three.reads s a b) (mem i j)) := by
  have w := invoke (Seq.mp.liftTree (Δ := Γ) memberAtProof) memberAtUniform hs ha hb hi hj
  exact ((w.mp (Seq.pair u v)).mp m).mp (Seq.pair p q)

end LTF.UG3.Arity
