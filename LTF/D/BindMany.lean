import LTF.D.BandRead

/-! Keep the premise available while introducing several arithmetic
witnesses in a specified order. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open LTF.D.Internal.Supply (hide raise raiseSucc)

theorem carry (n k : Nat) (q : Form n) (p r : Form (n+k))
    (h : Proof [] (.imp (q.sub (raise n k)) (.imp p r))) :
    Proof [] (.imp q (.imp (hide n k p) (hide n k r))) := by
  induction k with
  | zero =>
    rw [Supply.identitySub] at h
    exact h
  | succ k ih =>
    rw [hide, hide]
    apply ih (.ex p) (.ex r)
    rw [raiseSucc] at h
    let b := q.sub (raise n k)
    apply Proof.intro
    apply Proof.intro
    apply withWitness (Proof.here (.ex p) [b])
    have f : Proof (p :: raiseCtx [.ex p,b]) b.lift :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact (h.closed.mp f).mp (.here _ _)

theorem keep (n k : Nat) (q : Form n) (p : Form (n+k))
    (h : Proof [] (.imp q (hide n k p))) :
    Proof [] (.imp q (hide n k (.and (q.sub (raise n k)) p))) := by
  have u := carry n k q p (.and (q.sub (raise n k)) p)
    (.intro (.intro (.pair ((Proof.here _ []).more p) (.here _ _))))
  have a := Proof.here q []
  exact .intro ((u.closed.mp a).mp (h.closed.mp a))

end LTF.D.Internal.Coordinates
