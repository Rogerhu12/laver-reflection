import LTF.TOP3.FullChoose

/-! Membership in the selected row implies membership in the
original row and the matrix. Their conjunction precludes a
negative selection test at this column. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


variable (tbl : Certified c g p v d)
include tbl

theorem fullFilter (ok : WF a) (low : lt a d) (small : lt (output a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : SelectedAt w v hi low a₀ y)
    (track : Following w y (output a) (num 0) u j)
    (tx : Env.At d b u.arg (num 0) x)
    (hit : presentIn p raw (u.col (num 0)) x (P.push j y)) :
    presentIn p raw (u.col (num 0)) x (P.push j a₀) ∧
      (verdict c g p v hi a).pos u := by
  have lim := u.front.bound (zero_le _)
  obtain ⟨z,k,eq⟩ := (rep.fullRead track.row track.fits lim).mp hit
  have o := Env.Good.ok w.valid source
  have q := (slots g p).valid o track.row k.1.2.1
  have oz := (slots g p).extend ((restrictedRows g p).member q k.1.2.2)
    (le_of_lt (track.edge.before (zero_le _) (zero_le _))) lim
  have base := (previous w u track.row track.edge).valid
  obtain ⟨f,fv,r,fz⟩ := Env.install (finite g p) base tx.1 oz
  obtain ⟨m,t⟩ := earlierRead (restrictedRows g p) o track.edge
    (le_of_lt (affordable hi low)) fv r fz k
  exact ⟨⟨z,m,eq⟩,(chosenMatrix tbl hi ok low small track tx eq fv r fz).mpr t⟩

theorem fullFilterBack (mark : le (num 2) d)
    (ok : WF a) (low : lt a d) (small : lt (output a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : SelectedAt w v hi low a₀ y)
    (track : Following w y (output a) (num 0) u j)
    (tx : Env.At d b u.arg (num 0) x)
    (mem : presentIn p raw (u.col (num 0)) x (P.push j a₀))
    (yes : (verdict c g p v hi a).pos u)
    (no : (contains g p).deny.holds (x,P.push j y) u.col) : False := by
  obtain ⟨z,m,eq⟩ := mem
  have q := Env.Good.ok u.valid (track.kept _ (indices a).first (indices a).second _ source)
  have oz := (restrictedRows g p).member q m
  have base := (previous w u track.row track.edge).valid
  obtain ⟨f,fv,r,fz⟩ := Env.install (finite g p) base tx.1 oz
  have t := (chosenMatrix tbl hi ok low small track tx eq fv r fz).mp yes
  obtain ⟨q,k,b⟩ := Relative.returning track.row track.edge hi
  obtain ⟨fixed,read⟩ := laterRead (restrictedPrior g p) (Env.Good.ok w.valid source)
    b (le_trans (depthLow a) (succ_le_of_lt low)) (le_of_lt hi) w.valid fv r fz m t
  have sm := lt_of_le_of_lt (T.act_mono (u.front.mono mark (le_of_lt hi))) b.low
  have lim := lt_of_le_of_lt (T.act_mono (u.front.mono (zero_le _) (le_of_lt hi))) b.low
  have size : le (T.action k (S (w.col H))) (T.action q (u.col (num 0))) := by
    rw [b.comp.action]
    exact T.act_mono track.fits
  have pair := Full.act g eq b.row lim
  change P.push q z = z at fixed
  rw [fixed] at pair
  rw [numeral 1,numeral 0] at sm
  apply no q b.row sm
  change presentIn p raw (T.action q (u.col (num 0))) (P.push q x) (P.push q (P.push j y))
  rw [P.mul (oldOk g rep.1) b.row track.row b.comp (lt_of_le_of_lt size lim)]
  exact (rep.fullRead (b.comp.row b.row track.row) size lim).mpr ⟨z,read,pair⟩

#print axioms fullFilter
#print axioms fullFilterBack
end LTF.TOP3.Command.Heredity.Expiry