import LTF.UG2.CodeMove
import LTF.UG2.Relativize
import LTF.UG2.TransferCell

/-! Induction produces a shared syntax code for both truth graphs. No
external evaluator is used to decide the truth of a quantified formula. -/
namespace LTF.UG2.CodeSyntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open CodeAtoms (base)
open CodeRecord (record item)
open Sat (cert eval legal absent)
open Alphabet (key)
open CodeLaws (matrix)
open Relation (fresh)
open EntryCanon (query)
open AtomicClause (maps)

set_option maxRecDepth 8192

variable {Γ : List Formula} {p q : Formula} {s v r : Nat}

private def combineNeg (a : Seq Γ (item s v r 250 (neg (query r 251 s))))
    (b : Seq Γ (item s v r 251 p)) : Seq Γ (item s v r 250 (neg p)) := by
  let x := item s v r 250 (neg (query r 251 s))
  let y := item s v r 251 p
  have h : Seq [y,x] x := Seq.top.weak
  have k : Seq [y,x] y := Seq.top
  have t := TransferCell.chain (h.weak.spec.mp Seq.top)
    (Relativize.negative (k.weak.spec.mp Seq.top))
  have z := Seq.gen s t.intro (fresh (by simp [item,x,y,occurs]))
  exact ((Seq.mp.liftTree z.intro.intro.proof).mp a).mp b

private def combineImp (a : Seq Γ (item s v r 250 (imp (query r 251 s) (query r 252 s))))
    (b : Seq Γ (item s v r 251 p)) (c : Seq Γ (item s v r 252 q)) :
    Seq Γ (item s v r 250 (imp p q)) := by
  let x := item s v r 250 (imp (query r 251 s) (query r 252 s))
  let y := item s v r 251 p
  let z := item s v r 252 q
  have h : Seq [z,y,x] x := Seq.top.weak.weak
  have k : Seq [z,y,x] y := Seq.top.weak
  have l : Seq [z,y,x] z := Seq.top
  have t := TransferCell.chain (h.weak.spec.mp Seq.top)
    (Relativize.arrow (k.weak.spec.mp Seq.top) (l.weak.spec.mp Seq.top))
  have w := Seq.gen s t.intro (fresh (by simp [item,x,y,z,occurs]))
  exact (((Seq.mp.liftTree w.intro.intro.intro.proof).mp a).mp b).mp c

private def combineAll (i : Nat) {t : Nat}
    (a : Seq Γ (item s v r 250 (matrix i s t v (query r 252 t))))
    (b : Seq Γ (item t v r 252 p)) (side : (item t v r 252 p).occurs s = false) :
    Seq Γ (item s v r 250 (matrix i s t v p)) := by
  let x := item s v r 250 (matrix i s t v (query r 252 t))
  let y := item t v r 252 p
  have h : Seq [y,x] x := Seq.top.weak
  have k : Seq [y,x] y := Seq.top
  let g := conj (maps t 6 v) (Assignment.off i s t)
  have d : Seq [y] (iff (imp g (query r 252 t)) (imp g p)) := by
    have m : Seq [y] y := Seq.top
    have u : Seq [g,y] (iff (query r 252 t) p) := m.weak.spec.mp Seq.top.first
    exact Seq.pair (Seq.intro (Seq.intro
      ((u.intro.weak.weak.mp Seq.top).first.mp (Seq.top.weak.mp Seq.top))))
      (Seq.intro (Seq.intro
        ((u.intro.weak.weak.mp Seq.top).second.mp (Seq.top.weak.mp Seq.top))))
  have e := (Relativize.every t (fresh (by simp [y,item,occurs])) d).intro
  have z := TransferCell.chain (h.weak.spec.mp Seq.top)
    ((Seq.mp.liftTree e.proof).mp k.weak)
  have w := Seq.gen s z.intro ((fresh (i := s) (Γ := [x]) (by simp [x,item,occurs])).cons side)
  exact ((Seq.mp.liftTree w.intro.intro.proof).mp a).mp b

private def eliminate {x : Nat} (l : legal p) (k : x = 251 ∨ x = 252)
    (d : Rule base (ex 250 (cert p 250))) : Seq [base] (ex x (cert p x)) :=
  ⟨LTF.U1.cut d (CodeMove.switch l x k)⟩

private def negative (l : legal p) (d : Rule base (ex 250 (cert p 250))) :
    Rule base (ex 250 (cert (neg p) 250)) := by
  have l' : legal (neg p) := l
  have h : Seq [cert p 251,base] base := Seq.top.weak
  have w : Seq [cert p 251,base] (cert p 251) := Seq.top
  have x := ((Seq.mp.liftTree CodeRecord.negative).mp h.second).mp w.first
  have y : Seq [cert p 251,base] (ex 250 (cert (neg p) 250)) := by
    have f := absent (x := 250) (c := 251) (by unfold Sat.unused; decide) p l (by decide +kernel)
    apply Seq.obtainEx x _ ((fresh (i := 250) (Γ := [base]) (by decide +kernel)).cons f)
      (by simp [ex,occurs])
    have t : Seq [record 250 CodeRecord.n,cert p 251,base] (record 250 CodeRecord.n) := Seq.top
    have a := combineNeg t.second.first w.weak.second.first
    have b := combineNeg t.second.second.first w.weak.second.second.first
    have c := combineNeg t.second.second.second.first w.weak.second.second.second.first
    have g := combineNeg t.second.second.second.second w.weak.second.second.second.second
    exact Seq.witness 250 (Seq.pair t.first (Seq.pair a (Seq.pair b (Seq.pair c g))))
  exact (Seq.obtainEx (eliminate l (.inl rfl) d) y (fresh (by decide +kernel))
    (CodeMove.clear l' (.inl rfl))).intro.proof

private def arrow (l : legal p) (m : legal q)
    (d : Rule base (ex 250 (cert p 250))) (e : Rule base (ex 250 (cert q 250))) :
    Rule base (ex 250 (cert (imp p q) 250)) := by
  have l' : legal (imp p q) := ⟨l,m⟩
  let Δ := [cert q 252,cert p 251,base]
  have h : Seq Δ base := Seq.top.weak.weak
  have w : Seq Δ (cert p 251) := Seq.top.weak
  have j : Seq Δ (cert q 252) := Seq.top
  have x := ((Seq.mp.liftTree CodeRecord.arrow).mp h.second).mp (Seq.pair w.first j.first)
  have y : Seq Δ (ex 250 (cert (imp p q) 250)) := by
    have f := absent (x := 250) (c := 251) (by unfold Sat.unused; decide) p l (by decide +kernel)
    have k := absent (x := 250) (c := 252) (by unfold Sat.unused; decide) q m (by decide +kernel)
    apply Seq.obtainEx x _ (((fresh (i := 250) (Γ := [base]) (by decide +kernel)).cons f).cons k)
      (by simp [ex,occurs])
    have t : Seq (record 250 CodeRecord.i::Δ) (record 250 CodeRecord.i) := Seq.top
    have a := combineImp t.second.first w.weak.second.first j.weak.second.first
    have b := combineImp t.second.second.first w.weak.second.second.first j.weak.second.second.first
    have c := combineImp t.second.second.second.first w.weak.second.second.second.first
      j.weak.second.second.second.first
    have g := combineImp t.second.second.second.second w.weak.second.second.second.second
      j.weak.second.second.second.second
    exact Seq.witness 250 (Seq.pair t.first (Seq.pair a (Seq.pair b (Seq.pair c g))))
  have f := absent (x := 252) (c := 251) (by unfold Sat.unused; decide) p l (by decide +kernel)
  have z := Seq.obtainEx (eliminate m (.inr rfl) e).weak y
    ((fresh (i := 252) (Γ := [base]) (by decide +kernel)).cons f) (CodeMove.clear l' (.inr rfl))
  exact (Seq.obtainEx (eliminate l (.inl rfl) d) z (fresh (by decide +kernel))
    (CodeMove.clear l' (.inl rfl))).intro.proof

private theorem outside (l : legal p) {t : Nat} (k : Sat.ports s t)
    (a : v = 3 ∨ v = 4) (b : r = 8 ∨ r = 9) :
    (item t v r 252 (eval p t s v r)).occurs s = false := by
  unfold Sat.ports at k
  have u : Sat.unused s := by unfold Sat.unused; omega
  have tne : s ≠ t := by omega
  have vne : s ≠ v := by omega
  have z := Sat.quiet u p l (t := s) (r := r) tne vne
  have x := Sat.queryFree u.1 (show s ≠ r by omega) (show s ≠ 252 by omega) tne
  have y := Sat.mapFree u.1 tne vne
  simp [item,occurs,iff,conj,z,x,y]

private def quantify (i : Nat) (hi : i ∈ Alphabet.names) (l : legal p)
    (d : Rule base (ex 250 (cert p 250))) : Rule base (ex 250 (cert (all i p) 250)) := by
  have l' : legal (all i p) := ⟨hi,l⟩
  let Δ := [cert p 252,base]
  have h : Seq Δ base := Seq.top.weak
  have w : Seq Δ (cert p 252) := Seq.top
  have b := (Seq.mp.liftTree (Alphabet.memKey i hi)).mp h.first
  have x := ((Seq.mp.liftTree (CodeAtoms.quantify i)).mp h.second).mp (Seq.pair b w.first)
  have y : Seq Δ (ex 250 (cert (all i p) 250)) := by
    have f := absent (x := 250) (c := 252) (by unfold Sat.unused; decide) p l (by decide +kernel)
    apply Seq.obtainEx x _ ((fresh (i := 250) (Γ := [base]) (by decide +kernel)).cons f)
      (by simp [ex,occurs])
    have t : Seq (record 250 (CodeRecord.a (key i))::Δ) (record 250 (CodeRecord.a (key i))) :=
      Seq.top
    have z := combineAll (key i) t.second.first w.weak.second.second.first
      (outside l (.inl ⟨rfl,rfl⟩) (.inl rfl) (.inl rfl))
    have r := combineAll (key i) t.second.second.first w.weak.second.first
      (outside l (.inr ⟨rfl,rfl⟩) (.inl rfl) (.inl rfl))
    have c := combineAll (key i) t.second.second.second.first w.weak.second.second.second.second
      (outside l (.inl ⟨rfl,rfl⟩) (.inr rfl) (.inr rfl))
    have g := combineAll (key i) t.second.second.second.second w.weak.second.second.second.first
      (outside l (.inr ⟨rfl,rfl⟩) (.inr rfl) (.inr rfl))
    exact Seq.witness 250 (Seq.pair t.first (Seq.pair z (Seq.pair r (Seq.pair c g))))
  exact (Seq.obtainEx (eliminate l (.inr rfl) d) y (fresh (by decide +kernel))
    (CodeMove.clear l' (.inr rfl))).intro.proof

def construct (p : Formula) (h : legal p) : Rule base (ex 250 (cert p 250)) := by
  cases p with
  | eq i j => exact CodeAtoms.equal i j h.1 h.2
  | mem i j => exact CodeAtoms.member i j h.1 h.2
  | neg p => exact negative h (construct p h)
  | imp p q => exact arrow h.1 h.2 (construct p h.1) (construct q h.2)
  | all i p => exact quantify i h.1 h.2 (construct p h.2)

end LTF.UG2.CodeSyntax
