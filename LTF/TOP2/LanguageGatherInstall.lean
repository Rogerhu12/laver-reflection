import LTF.TOP2.LanguageGatherReturn

/-!
# Installing the original witness on the compressed column

Only the source set and the parameters of the matrix are required to
be early. Slot zero uses the matching coming from a raw member of
the source. Slot one is restored to the original witness. The only
other slot which can differ lies above the width of the matrix.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Gather
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


variable {m q f : M}

theorem synced (tr : Track w y k u j)
    (ret : Relative.Return T h H R j q m w.col u.col)
    (src : (slots g p).ok (w.col (num 0)) a)
    (inputAt : Env.At d b u.arg (num 0) x)
    (e : presentIn p raw (u.col (num 0)) x (P.push j a))
    (witnessAt : Env.At d b u.arg (num 1) z)
    (eq : o.col (num 0) = T.action q (u.col (num 0)))
    (arg : o.arg = (Env.slots (finite g p) d).push q u.arg)
    (fv : Env.Good (slots g p) d b (o.col (num 0)) f)
    (off : Env.Off d b (num 1) o.arg f)
    (fz : Env.At d b f (num 1) z) :
    ∀ i r t, i ≠ k → Env.At d b u.arg i r → Env.At d b f i t →
      Full p raw (o.col (num 0)) r t := by
  have top := o.front.bound (zero_le _)
  have lim : lt (T.action q (u.col (num 0))) s := by rw [← eq]; exact top
  have lift := T.act_ge (le_of_lt (u.front.bound (zero_le _))) q
  intro i r t ne atR atT
  by_cases one : i = num 1
  · subst i
    rw [Env.Good.unique u.valid atR witnessAt,fv.unique atT fz]
    exact fullSelf g p (oldOk g (fv.ok fz))
  have oNow : Env.At d b o.arg i (P.push q r) := by
    rw [arg]
    exact Env.moved (finite g p) u.valid ret.row lim atR
  rw [fv.unique atT ((off i one _).mp oNow),eq]
  by_cases zero : i = num 0
  · subst i
    rw [Env.Good.unique u.valid atR inputAt]
    exact keepsInput tr ret src e lim
  obtain ⟨r₀,early⟩ := Env.Good.get w.valid atR.1
  have fixed : P.push q r = r := by
    rw [Env.Good.unique u.valid atR (tr.kept i ne zero one r₀ early)]
    exact P.fixed (P.valid (oldOk g (Env.Good.ok w.valid early)) tr.row
      (tr.edge.src.bound (zero_le _))) ret.witness.row
  rw [fixed]
  exact fullSelf g p (P.extend (oldOk g (Env.Good.ok u.valid atR)) lift lim)

def answer (k r : M) := existsC (num 1) (conj (holds (num 1) k) r)

theorem install (tbl : Certified c g p v d) (high : lt d H)
    (rep : Shelter.Prepared w y) (tr : Track w y k u j)
    (ret : Relative.Return T h H R j q m w.col u.col)
    (room : le (depth r) R) (size : le R H)
    (src : (slots g p).ok (w.col (num 0)) a)
    (inputAt : Env.At d b u.arg (num 0) x)
    (e : presentIn p raw (u.col (num 0)) x (P.push j a))
    (same : ∀ i, le i (depth r) → o.col i = T.action q (u.col i))
    (arg : o.arg = (Env.slots (finite g p) d).push q u.arg)
    (ok : WF r) (wide : le (Run.width r) k) (small : lt k d) (lo : lt (answer k r) d)
    (ne : k ≠ num 1) (yes : (verdict c g p v high r).pos u) :
    ∃ z, (Env.edit (finite g p) d).under (num 1) o z ∧
      (verdict c g p v high (holds (num 1) k)).pos z ∧
      (verdict c g p v high r).pos z := by
  have l := exLow lo
  have sub := conjLow l.2
  have eq := same _ (zero_le _)
  have top := o.front.bound (zero_le _)
  have lim : lt (T.action q (u.col (num 0))) s := by rw [← eq]; exact top
  have up : le (u.col (num 0)) (o.col (num 0)) := by
    rw [eq]
    exact T.act_ge (le_of_lt (u.front.bound (zero_le _))) q
  obtain ⟨z,atZ⟩ := Env.Good.get u.valid l.1
  have oz := Env.Good.ok u.valid atZ
  obtain ⟨f,fv,off,fz⟩ := Env.install (finite g p) o.valid l.1 ((slots g p).extend oz up top)
  let a₁ : Assign c g p d := ⟨o.col,o.time,f,o.bound,o.src,o.front,fv⟩
  let a₀ : Assign c g p d := ⟨o.col,o.time,u.arg,o.bound,o.src,o.front,
    (Env.slots (finite g p) d).extend u.valid up top⟩
  refine ⟨a₁,⟨rfl,rfl,off⟩,?_,?_⟩
  · have now : Env.At d b f k (P.push q (P.push j y)) := by
      apply (off k ne _).mp
      rw [arg]
      exact Env.moved (finite g p) u.valid ret.row lim tr.value
    exact (fullMem (w := a₁) tbl high sub.1 fz now).1.mpr
      (receives (o := o) rep tr ret size oz eq)
  have prior : (verdict c g p v high r).pos a₀ :=
    (matrixAt_iff high sub.2 a₀).mp
      (unchanged (w := w) (u := u) (o := o) high sub.2 ret room size same yes)
  have rel := synced (w := w) (u := u) (o := o) (f := f) tr ret src inputAt e atZ eq arg fv off fz
  exact fullSync (w := a₀) (u := a₁) tbl high sub.2 ok wide small rfl rfl rel prior

#print axioms synced
#print axioms install
end LTF.TOP3.Command.Heredity.Expiry.Gather
