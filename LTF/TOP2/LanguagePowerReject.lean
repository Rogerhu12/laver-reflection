import LTF.TOP2.LanguagePowerLogic
import LTF.TOP2.LanguagePowerCompare
import LTF.TOP2.LanguageSchemes

/-!
# Payment for the probes on the linked columns

Choose one common prefix for the positive test and its negation
before the compression. Both commands fit with one spare coordinate
for their respective disagreement checks.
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


open LTF.B (Fm)

def level (r : M) := conj (bridge r) (bridge (opposite r))

theorem guards (r : M) :
    lt (S (depth r)) (level r) ∧ lt (S (depth (opposite r))) (level r) := by
  have h (a : M) : le (depth a) (bridge a) :=
    le_trans (depthLow a) (succ_le_of_lt (Height.left ..))
  let x := bridge r
  let y := bridge (opposite r)
  have a : lt x (arrow x (opposite y)) := Height.left ..
  have b : lt y (arrow x (opposite y)) := lt_trans (Height.negSmall _) (Height.right ..)
  exact ⟨lt_of_le_of_lt (succ_le_of_lt (lt_of_le_of_lt (h r) a)) (Height.negSmall _),
    lt_of_le_of_lt (succ_le_of_lt (lt_of_le_of_lt (h (opposite r)) b)) (Height.negSmall _)⟩

theorem tall (high : lt d H) (lo : lt (probes r) d) : lt (S (level r)) H :=
  lt_of_le_of_lt (succ_le_of_lt (argR (argR (subLow (subLow lo))))) high

private theorem negative (f : Fm) :
    opposite (num f.code : M) = num (Fm.neg f).code := by
  simp only [Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem against (tbl : Certified c g p v d) (high : lt d H)
    (f : Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (low : lt (bridge r) d) (guard : lt (S (depth r)) R) (room : lt R H)
    (mem : lt (holds (num 0) (num 4)) d) (eq : lt (equal (num 1) (num 3)) d) :
    Against g p c v high room r := by
  rintro w u o ⟨⟨⟨a,z,y,link,atA,atZ,atY⟩,edge⟩,old⟩ alt new yes no path
  have ok : WF r := by
    rw [code]
    exact (B.HeadCheck.satGraph (M := M) Fin.elim0 B.Raw.wf (.num f.code) (.num 1)).mp
      (sound (B.Raw.wf.ground (B.Raw.wf_code f)) Fin.elim0)
  have quantLow := argR low
  obtain ⟨x,xw⟩ := Env.Good.get w.valid (Names.lhs (j := 1) _ mem)
  have xu := (alt.2.2 (num 0) (ne (by decide)) _).mp xw
  have yu := (alt.2.2 (num 2) (ne (by decide)) _).mp atY
  obtain ⟨i,iw⟩ := Env.Good.get w.valid (varLow quantLow)
  obtain ⟨k,ku⟩ := Env.Good.get u.valid (varLow quantLow)
  exact compare (w := w) (u := u) (o := o) tbl high f code free ok (argL low) guard room
    link ((fullMem (w := w) tbl high mem xw atA).1.mp edge) xw xu iw ku
    ((fullEq (w := w) tbl high eq iw atZ).mp old)
    ((fullEq (w := u) tbl high (argL (subLow quantLow)) ku yu).mp new)
    alt.2.1 alt.1 path yes no

theorem probesAt (tbl : Certified c g p v d) (logic : Legal c g p v hi)
    (f : Fm) (code : r = num f.code) (free : ∀ i, 2 ≤ i → f.free i = false)
    (lo : lt (probes r) d) (room : lt (level r) H)
    (known : watch g p c d (level r) room w) (path : Point.Step (num 10) w o) :
    (verdict c g p v hi (probes r)).pos o := by
  have l := subLow (subLow lo)
  have q := conjLow (argR (argR l))
  refine atProbes logic lo
    (against tbl hi f code free q.1 (guards r).1 room (argL l) (argL (argR l))) ?_ known path
  exact against tbl hi (.neg f) ((congrArg opposite code).trans (negative f)) free
    q.2 (guards r).2 room (argL l) (argL (argR l))

#print axioms guards
#print axioms against
#print axioms probesAt
end LTF.TOP3.Command.Heredity.Expiry.Power
