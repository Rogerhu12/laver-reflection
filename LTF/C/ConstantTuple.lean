import LTF.C.MixedSpace
import LTF.C.Quantified

/-! A constant assignment of arbitrary internal length. The domain and
the assigned value need not have a common prescribed rank bound. -/
namespace LTF.C.Hilbert.C2.Geometry.Constant
open Formula Ordered
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def diag (w i : Nat) := conj (mem i 6) (op w i 31)
private def keep (w : Nat) := ex 37 (diag w 37)
private def spec := all 0 (iff (mem 0 92) (conj (mem 0 62) (keep 0)))

private def separate : Tree (ex 92 spec) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have z : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (mem 0 62) (keep 0))))) := h.inst 62 (by decide)
  exact (Alpha.convert z (q := ex 92 spec) (by decide)).proof

private def pairs := all 36 (imp (mem 36 92)
  (ex 37 (ex 38 (conj (mem 37 6) (op 36 37 38)))))
private def clean : Rule spec pairs := by
  let Γ := [mem 36 92,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ (iff (mem 36 92) (conj (mem 36 62) (keep 36))) := h.inst 36 (by decide)
  let p := conj (mem 37 6) (op 36 37 38)
  have u : Seq Γ (ex 37 (ex 38 p)) := by
    apply Seq.obtainEx (t.first.mp Seq.top).second _ (fresh (by decide)) (by decide)
    apply Seq.witness 37
    let n := all 38 (neg p)
    have a : Seq (n::diag 36 37::Γ) n := Seq.top
    have b : Seq (diag 36 37::Γ) (diag 36 37) := Seq.top
    exact Seq.deny b.weak (a.inst 31 (by decide))
  exact (Seq.gen 36 u.intro (fresh (by decide))).intro.proof

def fixed := all 36 (imp (mem 36 6) (query 92 36 31))
private def base := all 36 (imp (mem 36 6) (query 62 36 31))
private def ambient : Rule (mem 31 3) (ex 62 base) := by
  let p := all 110 (all 112 (imp (conj (mem 110 6) (mem 112 3)) (query 62 110 112)))
  have f : Seq [mem 31 3] (ex 62 p) :=
    ((Seq.mp.liftTree (Tree.generalize 60 (Tree.generalize Descent.A MixedSpace.mixed))).inst
      6 (by decide)).inst 3 (by decide)
  have d : Seq [mem 31 3] (ex 62 base) := by
    apply Seq.obtainEx f _ (fresh (by decide)) (by decide)
    have h : Seq [p,mem 31 3] p := Seq.top
    have b : Seq [p,mem 31 3] (imp (conj (mem 36 6) (mem 31 3)) (query 62 36 31)) :=
      (h.inst 36 (by decide)).inst 31 (by decide)
    have m : Seq [mem 36 6,p,mem 31 3] (mem 31 3) := Seq.top.weak.weak
    exact Seq.witness 62 (Seq.gen 36 (b.weak.mp (Seq.pair Seq.top m)).intro (fresh (by decide)))
  exact d.intro.proof

private def hits : Tree (imp (base) (imp spec fixed)) := by
  let Γ := [mem 36 6,spec,base]
  have x : Seq Γ (mem 36 6) := Seq.top
  have h : Seq Γ spec := Seq.top.weak
  have k : Seq Γ (base) := Seq.top.weak.weak
  have t : Seq Γ (iff (mem 16 92) (conj (mem 16 62) (keep 16))) := h.inst 16 (by decide)
  have z : Seq Γ (query 92 36 31) := by
    apply Seq.obtainEx (k.spec.mp x) _ (fresh (by decide)) (by decide)
    let p := conj (mem 16 62) (op 16 36 31)
    have w : Seq (p::Γ) p := Seq.top
    have u : Seq (p::Γ) (keep 16) := by
      let n := all 37 (neg (diag 16 37))
      have r : Seq (n::p::Γ) n := Seq.top
      exact Seq.deny (Seq.pair x.weak w.second).weak (r.inst 36 (by decide))
    exact Seq.witness 16 (Seq.pair (t.second.weak.mp (Seq.pair w.first u)) w.second)
  exact (Seq.gen 36 z.intro (fresh (by decide))).intro.intro.proof

private def inject : Tree (imp (op 16 37 31) (imp (op 16 36 38)
    (conj (eq 37 36) (eq 31 38)))) := by
  let g := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 31) (imp (op 16 36 38)
      (conj (eq 37 36) (eq 31 38)))) :=
    (((((Seq.mp.liftTree g).inst 16 (by decide)).inst 37 (by decide)).inst 31 (by decide)).inst
      36 (by decide)).inst 38 (by decide)
  exact h.proof

private def unique : Rule spec (imp (query 92 36 38) (eq 31 38)) := by
  let Γ := [query 92 36 38,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ (iff (mem 16 92) (conj (mem 16 62) (keep 16))) := h.inst 16 (by decide)
  have z : Seq Γ (eq 31 38) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (mem 16 92) (op 16 36 38)
    have w : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (t.first.weak.mp w.first).second _ (fresh (by decide)) (by decide)
    have a : Seq (diag 16 37::p::Γ) (diag 16 37) := Seq.top
    have b := ((Seq.mp.liftTree inject).mp a.second).mp w.second.weak
    exact b.second
  exact z.intro.intro.proof

private def complete : Tree (imp spec (imp fixed (Coordinate.total 92 6))) := by
  let Γ := [mem 36 6,fixed,spec]
  have d : Seq Γ fixed := Seq.top.weak
  have s : Seq Γ spec := Seq.top.weak.weak
  let p := conj (query 92 36 37) (all 38 (imp (query 92 36 38) (eq 37 38)))
  have k := Seq.gen 38 ((Seq.mp.liftTree unique).mp s) (fresh (by decide))
  have e : Seq Γ (ex 37 p) := by
    let n := all 37 (neg p)
    have a : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (d.spec.mp Seq.top) k).weak (a.inst 31 (by decide))
  exact (Seq.gen 36 e.intro (fresh (by decide))).intro.intro.proof

def result := conj (maps 92 6 3) fixed

def assignment : Rule (mem 31 3) (ex 92 result) := by
  have a : Seq [mem 31 3] (ex 62 base) := ⟨ambient⟩
  have d : Seq [mem 31 3] (ex 92 result) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    let Γ := [spec,base,mem 31 3]
    have s : Seq Γ spec := Seq.top
    have f := ((Seq.mp.liftTree hits).mp (Seq.top.weak : Seq Γ base)).mp s
    have t := ((Seq.mp.liftTree complete).mp s).mp f
    have u : Seq Γ (all 36 (all 37 (imp (query 92 36 37) (mem 37 3)))) := by
      have p : Seq Γ (imp (query 92 36 37) (eq 31 37)) :=
        ((Seq.mp.liftTree (Tree.generalize 38 unique)).inst 37 (by decide)).mp s
      have m : Seq Γ (mem 31 3) := Seq.top.weak.weak
      have z : Seq (query 92 36 37::Γ) (mem 37 3) := eqMove (p.weak.mp Seq.top) m.weak rfl
      exact Seq.gen 36 (Seq.gen 37 z.intro (fresh (by decide))) (fresh (by decide))
    exact Seq.witness 92 (Seq.pair (Seq.pair (Seq.pair ((Seq.mp.liftTree clean).mp s) t) u) f)
  exact d.intro.proof

#print axioms assignment
end LTF.C.Hilbert.C2.Geometry.Constant
