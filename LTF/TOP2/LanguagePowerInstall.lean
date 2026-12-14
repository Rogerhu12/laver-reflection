import LTF.TOP2.LanguagePowerReject
import LTF.TOP2.LanguageFullCover

/-!
# The chosen set contains the original probe argument

A challenge chooses an arbitrary admissible name. Its translate
is present in the new assignment. Install the original name in
slot three on that same column. Both copies retain their links
to the early domain from slot four.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


variable {q m : M} {u' : Assign c g p d}

private theorem stored (rep : Shelter.Prepared w y)
    (tr : Following w y (num 5) (num 2) u j)
    (e : Edge T h H u.col o.col)
    (ret : Relative.Return T h H R j q m w.col o.col) (high : le R H)
    (ok : (slots g p).ok (o.col (num 0)) z)
    (eq : u'.col (num 0) = T.action q (o.col (num 0))) :
    presentIn p raw (u'.col (num 0)) z (P.push q (P.push j y)) := by
  have lim := u'.front.bound (zero_le _)
  have size : le (T.action m (S (w.col H))) (u'.col (num 0)) := by
    rw [ret.comp.action,eq]
    exact T.act_mono (le_trans tr.fits (le_of_lt (e.before (zero_le _) (zero_le _))))
  have kept : Shelter.initial (slots g p) (w.col (num 0)) (w.col H) m z := by
    refine ⟨ret.comp.row ret.row ret.prior,ret.small high,?_⟩
    change (slots g p).ok (image T m w.col (num 0)) z
    rw [ret.agree _ (zero_le _)]
    exact ok
  have late : le (o.col (num 0)) (u'.col (num 0)) := by
    rw [eq]
    exact T.act_ge (le_of_lt (o.front.bound (zero_le _))) q
  rw [P.mul (oldOk g rep.1) ret.row ret.prior ret.comp (lt_of_le_of_lt size lim)]
  exact (rep.fullRead (ret.comp.row ret.row ret.prior) size lim).mpr
    ⟨z,kept,fullSelf g p (P.extend (oldOk g ok) late lim)⟩

theorem install (tbl : Certified c g p v d) (high : lt d H)
    (rep : Shelter.Prepared w y) (tr : Following w y (num 5) (num 2) u j)
    (src : Env.At d b w.arg (num 4) a) (oz : Env.At d b u.arg (num 2) z)
    (path : Point.Step (num 15) u o)
    (ret : Relative.Return T h H (S R) j q m w.col o.col)
    (room : lt (S R) H) (short : lt R H)
    (same : ∀ i, le i R → u'.col i = T.action q (o.col i))
    (arg : u'.arg = (Env.slots (finite g p) d).push q o.arg)
    (lo : lt (num 3) d) (mem : lt (holds (num 3) (num 5)) d) :
    ∃ s, Alt (num 3) u' s ∧ (verdict c g p v high (holds (num 3) (num 5))).pos s ∧
      watch g p c d R short s := by
  have e := Point.forward path (num_lt.mpr (by decide : 0 < 15))
  have early := (slots g p).valid (Env.Good.ok w.valid src) tr.row
    (tr.edge.src.bound (zero_le _))
  have link := start (g := g) (p := p) tr.edge e ret room u'.front same early (Env.Good.ok u.valid oz)
  have eq := same _ (zero_le _)
  have top := u'.front.bound (zero_le _)
  have lim : lt (T.action q (o.col (num 0))) s := by rw [← eq]; exact top
  have fixed : P.push q (P.push j a) = P.push j a := P.fixed (oldOk g early) ret.witness.row
  have atA : Env.At d b u'.arg (num 4) (P.push j a) := by
    have was := (tr.later path).kept (num 4) (ne (by decide)) (ne (by decide)) _ src
    have moved : Env.At d b ((Env.slots (finite g p) d).push q o.arg) (num 4)
        (P.push q (P.push j a)) := Env.moved (finite g p) o.valid ret.row lim was
    rw [fixed] at moved
    rw [arg]
    exact moved
  have wasZ : Env.At d b o.arg (num 2) z := by rw [path.2.1]; exact oz
  have atY : Env.At d b u'.arg (num 2) (P.push q z) := by
    rw [arg]
    exact Env.moved (finite g p) o.valid ret.row lim wasZ
  have atB : Env.At d b u'.arg (num 5) (P.push q (P.push j y)) := by
    rw [arg]
    exact Env.moved (finite g p) o.valid ret.row lim (tr.later path).value
  have up : le (o.col (num 0)) (u'.col (num 0)) := by
    rw [eq]
    exact T.act_ge (le_of_lt (o.front.bound (zero_le _))) q
  have ok := Env.Good.ok o.valid wasZ
  obtain ⟨f,fv,off,fz⟩ := Env.install (finite g p) u'.valid lo ((slots g p).extend ok up top)
  let v' : Assign c g p d := ⟨u'.col,u'.time,f,u'.bound,u'.src,u'.front,fv⟩
  refine ⟨v',⟨rfl,rfl,off⟩,?_,P.push j a,z,P.push q z,link,
    (off (num 4) (ne (by decide)) _).mp atA,fz,(off (num 2) (ne (by decide)) _).mp atY⟩
  exact (fullMem (w := v') tbl high mem fz ((off (num 5) (ne (by decide)) _).mp atB)).1.mpr
    (stored (o := o) (u' := u') rep tr e ret (le_of_lt room) ok eq)

#print axioms install
end LTF.TOP3.Command.Heredity.Expiry.Power
