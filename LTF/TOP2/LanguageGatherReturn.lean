import LTF.TOP2.LanguageGatherTrack

/-!
# Returning to the chosen set of witnesses

The original candidate, before action by the return row, belongs
to the moved set. The input retains a matching representative,
even if its raw edge was first visible after the choice of set.
The row translated by itself transports the positive matrix while
fixing the entire original argument tape.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


variable {q m : M}

theorem receives (rep : Shelter.Prepared w y)
    (tr : Track w y k u j)
    (ret : Relative.Return T h H R j q m w.col u.col) (high : le R H)
    (ok : (slots g p).ok (u.col (num 0)) z)
    (eq : o.col (num 0) = T.action q (u.col (num 0))) :
    presentIn p raw (o.col (num 0)) z (P.push q (P.push j y)) := by
  have lim := o.front.bound (zero_le _)
  have size : le (T.action m (S (w.col H))) (o.col (num 0)) := by
    rw [ret.comp.action,eq]
    exact T.act_mono tr.fits
  have kept : Shelter.initial (slots g p) (w.col (num 0)) (w.col H) m z := by
    refine ⟨ret.comp.row ret.row ret.prior,ret.small high,?_⟩
    change (slots g p).ok (image T m w.col (num 0)) z
    rw [ret.agree _ (zero_le _)]
    exact ok
  have late : le (u.col (num 0)) (o.col (num 0)) := by
    rw [eq]
    exact T.act_ge (le_of_lt (u.front.bound (zero_le _))) q
  rw [P.mul (oldOk g rep.1) ret.row ret.prior ret.comp (lt_of_le_of_lt size lim)]
  exact (rep.fullRead (ret.comp.row ret.row ret.prior) size lim).mpr
    ⟨z,kept,fullSelf g p (P.extend (oldOk g ok) late lim)⟩

theorem keepsInput (tr : Track w y k u j)
    (ret : Relative.Return T h H R j q m w.col u.col)
    (src : (slots g p).ok (w.col (num 0)) a)
    (e : presentIn p raw (u.col (num 0)) x (P.push j a))
    (lim : lt (T.action q (u.col (num 0))) s) :
    Full p raw (T.action q (u.col (num 0))) x (P.push q x) := by
  obtain ⟨t,edge,matchX⟩ := e
  have early := (slots g p).valid src tr.row (tr.edge.src.bound (zero_le _))
  have now := (slots g p).extend early
    (le_of_lt (tr.edge.before (zero_le _) (zero_le _))) (u.front.bound (zero_le _))
  have fixed := restrictedPrior g p early now edge ret.witness.row
  change P.push q t = t at fixed
  have moved := Full.act g matchX ret.row lim
  rw [fixed] at moved
  exact Full.chain g (Full.raise g matchX (T.act_ge (le_of_lt (u.front.bound (zero_le _))) q)
    lim) (Full.rev g moved)

theorem unchanged (high : lt d H) (low : lt a d)
    (ret : Relative.Return T h H R j q m w.col u.col)
    (room : le (depth a) R) (size : le R H)
    (same : ∀ i, le i (depth a) → o.col i = T.action q (u.col i))
    (yes : (verdict c g p v high a).pos u) :
    (matrixAt c g p v high low).holds u.arg o.col := by
  let B := matrixAt c g p v high low
  obtain ⟨other,agree⟩ := ret.witness.twin ret.edge.src
  have row : Row T h (T.star q q) :=
    ⟨other.small,fun i z => other.fix i (lt_of_lt_of_le z u.front.start)⟩
  have leH := le_trans room size
  have lim : lt (T.action (T.star q q) (u.col (depth a))) s := by
    rw [agree _ room]
    exact lt_of_le_of_lt (T.act_mono (u.front.mono room size)) ret.low
  have f := u.front.cut leH
  have pushed := B.move f u.valid row lim ((matrixAt_iff high low _).mpr yes)
  have hit := B.congr (f.map lim) (o.front.cut leH)
    ((Env.slots (finite g p) d).valid u.valid row ((f.map lim).bound (zero_le _)))
    (fun i hi => (agree i (le_trans hi room)).trans (same i hi).symm) pushed
  rw [(Env.slots (finite g p) d).fixed u.valid other] at hit
  exact hit

#print axioms receives
#print axioms keepsInput
#print axioms unchanged
end LTF.TOP3.Command.Heredity.Expiry.Gather
