import LTF.DESCENT.UnionSupport

/-! Read a member at a later column. In the converse direction the
two positive edges are saturated separately. Match their middle
representatives before applying the return row to the raw path. -/
namespace LTF.DESCENT.Flat
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity hiding Assign finite
open LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w u o : Assign c g p d}

theorem decode (rep : Stored w a y) (ok : (slots g p).ok (w.col (num 0)) a)
    (tr : Following w y i k u j)
    (hit : presentIn p raw (u.col (num 0)) z (P.push j y)) :
    ∃ x, raw (u.col (num 0)) x (P.push j a) ∧ presentIn p raw (u.col (num 0)) z x := by
  have lim := u.front.bound (zero_le _)
  obtain ⟨n,⟨_,_,sm,path⟩,eq⟩ := (rep.fullRead tr.row tr.fits lim).mp hit
  have low := le_of_lt (tr.edge.before (zero_le _) (zero_le _))
  have now := (twice (restrictedRows g p)).up ((slots g p).valid ok tr.row sm) low lim path
  obtain ⟨x,r,s⟩ := now
  exact ⟨x,r,n,s,eq⟩

theorem reply (rep : Stored w a y) (ok : (slots g p).ok (w.col (num 0)) a)
    (tr : Following w y i k u j) (high : lt (S (S (num 0))) H)
    (first : presentIn p raw (u.col (num 0)) x (P.push j a))
    (second : presentIn p raw (u.col (num 0)) z x)
    (no : (contains g p).deny.holds (z,P.push j y) u.col) : False := by
  obtain ⟨n,path,same⟩ := matchTwo g u.front.base first second
  obtain ⟨q,r,ret⟩ := Relative.returning tr.row tr.edge high
  have lim := u.front.bound (zero_le _)
  have bound := lt_of_le_of_lt (T.act_mono (u.front.mono (zero_le _) (le_of_lt high))) ret.low
  have old := P.valid (oldOk g ok) tr.row (tr.edge.src.bound (zero_le _))
  have now := P.extend old (le_of_lt (tr.edge.before (zero_le _) (zero_le _))) lim
  have fix := fixedTwo g old now path ret.witness.row ret.row bound
  have row := ret.comp.row ret.row ret.prior
  have recorded : family w a r n := by
    refine ⟨ret.small (le_of_lt high),row,?_,?_⟩
    · change lt (image T r w.col (num 0)) s
      rwa [ret.agree _ (zero_le _)]
    change two raw (image T r w.col (num 0)) n (P.push r a)
    rwa [ret.agree _ (zero_le _),ret.earlier (oldOk g ok)]
  have fits : le (T.action r (S (w.col H))) (T.action q (u.col (num 0))) := by
    rw [ret.comp.action]
    exact T.act_mono tr.fits
  apply no q ret.row ret.low
  change presentIn p raw (T.action q (u.col (num 0))) (P.push q z) (P.push q (P.push j y))
  rw [P.mul (oldOk g rep.1) ret.row ret.prior ret.comp (lt_of_le_of_lt fits bound)]
  have moved := Full.act g same ret.row bound
  rw [fix] at moved
  exact (rep.fullRead row fits bound).mpr ⟨n,recorded,moved⟩

#print axioms decode
#print axioms reply
end LTF.DESCENT.Flat
