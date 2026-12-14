import LTF.TOP2.BranchFullRise

/-!
# One command for three nested block boundaries

The largest boundary is an ordinal. Its two named predecessors thereby
inherit ordinalhood. Each of the three no-maximum clauses is checked
on its own unrestricted antecedent. The bottom witness for nonemptiness
is installed in the order clause.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Blocks
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord before comparable mem_ord)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X n l r x y z a e f m q : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def bodyC (i j k a e r : M) :=
  conj (conj (ordinalC k a e r) (orderC i j k r)) (climbsC i j k a e)

def code (i j k a e r : M) := existsC i (existsC j (existsC k (bodyC i j k a e r)))

structure Distinct (i j k a e r : M) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ia : i ≠ a
  ie : i ≠ e
  ja : j ≠ a
  je : j ≠ e
  ka : k ≠ a
  ke : k ≠ e
  ae : a ≠ e
  ir : i ≠ r
  jr : j ≠ r
  kr : k ≠ r
  ar : a ≠ r

section
variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem bodyAt (lo : lt (bodyC i j k a e r) d) (ne : Distinct i j k a e r)
    (left : Reads w i x (num 0)) (mid : Reads w j y (num 0)) (right : Reads w k z (num 0))
    (pos : lt (num 0) x) (xy : lt x y) (yz : lt y z) (small : lt z h)
    (path : Point.Step (num 15) w o) :
    (verdict c g p v hi (bodyC i j k a e r)).pos o := by
  obtain ⟨u,time,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 13) (j := 2) path
  obtain ⟨m,first,tail⟩ := Frame.parts (i := 11) (j := 2) time
  apply logic.andYes lo last
  · have l := conjLow (conjLow lo).1
    apply logic.andYes (conjLow lo).1 tail
    · exact ordinalAt tbl logic l.1 ne.ka ne.ke ne.ae ne.ar small right first
    obtain ⟨_,start,rest⟩ := Frame.parts (i := 6) (j := 5) first
    exact (verdict c g p v hi _).pos.stable rest
      (orderAt tbl logic l.2 ne.ir ne.jr ne.kr left mid right pos xy yz small start)
  have sy := lt_trans yz small
  exact (verdict c g p v hi _).pos.stable tail
    (climbsAt tbl logic (conjLow lo).2 ne.ia ne.ie ne.ja ne.je ne.ka ne.ke ne.ae
      left mid right (lt_trans xy sy) sy small first)

theorem chainAt (lo : lt (code i j k a e r) d) (ne : Distinct i j k a e r)
    (small : lt (num 3) h) :
    LTF.TOP3.Command.Valid (Test.top _) (verdict c g p v hi) (num 21) (code i j k a e r) := by
  have yz : lt (num 2 : M) (num 3) := num_lt.mpr (by decide : 2 < 3)
  have xy : lt (num 1 : M) (num 2) := num_lt.mpr (by decide : 1 < 2)
  have sy := lt_trans yz small
  apply validAt
  intro w o path
  obtain ⟨u,hit,left⟩ := install w (exLow lo).1 (lt_trans xy sy)
  apply logic.exLater (k := 19) lo path hit
  intro z time
  have l := (exLow lo).2
  obtain ⟨u',edit,mid⟩ := install u (exLow l).1 sy
  apply logic.exLater (k := 17) l time edit
  intro z' step
  have b := (exLow l).2
  obtain ⟨u'',last,right⟩ := install u' (exLow b).1 small
  apply logic.exLater (k := 15) b step last
  intro v' f
  exact bodyAt tbl logic (exLow b).2 ne ((left.edit edit ne.ij).edit last ne.ik)
    (mid.edit last ne.jk) right zero_lt_one xy yz small f

end
#print axioms bodyAt
#print axioms chainAt
end LTF.TOP3.Command.Heredity.Expiry.Blocks
