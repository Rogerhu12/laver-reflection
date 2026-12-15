import LTF.TOP3.FullDecode

/-! In the reverse direction, saturated membership in the source
set supplies an actual input representative. We evaluate at that
representative using the same matrix and the same free parameters. -/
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


theorem fullEncode (tbl : Certified c g p v d) (high : lt d H)
    (low : lt a d) (ok : WF a) (small : lt (output a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (track : Following w y (output a) (num 1) u j)
    (t : Alt (num 0) u o) (z₁ : Env.At d b u.arg (num 1) z)
    (edge : lt (Names.holds (num 0) (input a)) d)
    (hit : (verdict c g p v high (Names.holds (num 0) (input a))).pos o)
    (yes : (verdict c g p v high a).pos o) :
    ∃ x, Evaluated (finite g p) raw (matrixAt c g p v high low) u.col (P.push j a₀)
      ((Env.slots (finite g p) d).push j w.arg) x z := by
  have keep := track.kept _ (indices a).first (inputNe a) _ source
  have atA := (t.2.2 _ (indices a).second _).mp keep
  have var := Names.lhs (j := 1) (input a) edge
  obtain ⟨x,x₀⟩ := Env.Good.get o.valid var
  have mem := (fullMem (w := o) tbl high edge x₀ atA).1.mp hit
  rw [← t.2.1] at mem
  obtain ⟨x',m,q⟩ := mem
  have ox := (restrictedRows g p).member (Env.Good.ok u.valid keep) m
  have oz := Env.Good.ok u.valid z₁
  have base := (previous w u track.row track.edge).valid
  obtain ⟨i,iv,k,i₁⟩ := Env.install (finite g p) base z₁.1 oz
  obtain ⟨f,fv,n,f₀⟩ := Env.install (finite g p) iv var ox
  have h : num 1 ≠ (num 0 : M) := by
    intro e
    have w := zero_lt_one (M := M)
    rw [e] at w
    exact lt_irrefl _ w
  have f₁ := (n _ h _).mp i₁
  let w' : Assign c g p d := ⟨u.col,u.time,f,u.bound,u.src,u.front,fv⟩
  have own := (fullAlign (w' := w') tbl high low ok small track t x₀ z₁
    rfl rfl k n f₀ f₁ q (fullSelf g p (oldOk g oz))).mp yes
  exact ⟨x',m,i,f,k,n,fv,f₀,f₁,(matrixAt_iff high low w').mpr own⟩

#print axioms fullEncode
end LTF.TOP3.Command.Heredity.Expiry