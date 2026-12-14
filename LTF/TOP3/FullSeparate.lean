import LTF.TOP3.FullSigns

/-! Equating the two outputs to a shared fresh value precludes
a membership distinction immediately. -/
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

theorem noGap (l : le (S (S (num 0))) H) (f : Front s h H C)
    (ox : (slots g p).ok (C (num 0)) x) (oy : (slots g p).ok (C (num 0)) y)
    (eq : Full p raw (C (num 0)) x y)
    (q : miss (swap (contains g p)) C x y) : False := by
  obtain ⟨z,a,k,n⟩ := q
  have t := presentCongr g f.base eq (fullSelf g p (oldOk g a)) k
  exact (contains g p).clash (x := (y,z)) (f.cut l) ⟨oy,a⟩ t n

private theorem fullSame (l : le (S (S (num 0))) H)
    (tbl : Certified c g p v d)
    (ne : i ≠ num 1) (small : lt i d) (hc : lt (equal (num 1) i) d)
    (pair : Unique.Paired (contains g p)
      ((verdict c g p v hi a).pos.both (verdict c g p v hi (equal (num 1) i)).pos)
      ((verdict c g p v hi a).pos.both (verdict c g p v hi (equal (num 1) i)).pos)
      w u x y) : False := by
  obtain ⟨z,wz⟩ := Env.Good.get w.valid small
  have ex := (fullEq (w := w) tbl hi hc pair.outL wz).mp pair.left.2
  have ey := (fullEq (w := u) tbl hi hc pair.outR ((pair.same.2.2 i ne _).mp wz)).mp pair.right.2
  rw [← pair.same.2.1] at ey
  have ox := Env.Good.ok w.valid pair.outL
  have oy := pair.second
  have eq := Full.chain g ex (Full.rev g ey)
  exact Or.elim pair.split (noGap l w.front ox oy eq) (noGap l w.front oy ox (Full.rev g eq))

theorem notBoth (l : le (S (S (num 0))) H) (tbl : Certified c g p v d)
    (logic : Legal c g p v hi)
    (small : lt (extra a) d) (low : lt (Unique.limit a (extra a)) d) :
    Closes (num 4) ((forallTest (verdict c g p v hi) a (extra a)).both
      (Unique.joint (contains g p) l (verdict c g p v hi a).pos (verdict c g p v hi a).pos)) := by
  rw [numeral 3,numeral 2,numeral 1,numeral 0]
  apply requireBoth logic low
  rintro w v e ⟨_,u,x,y,h⟩
  exact fullSame (hi := hi) (w := w) (u := u) l tbl (extraNe a) small (argR (subLow low)) h

#print axioms notBoth
end LTF.TOP3.Command.Heredity.Expiry
