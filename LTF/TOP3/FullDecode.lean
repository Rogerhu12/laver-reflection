import LTF.TOP3.FullAlign

/-! From positive membership in the chosen image, install a source
element and obtain both conjuncts of the image formula. -/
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


abbrev ImageAt (w : Assign c g p d) (v : M) (hi : lt d H) (low : lt a d)
    (a₀ y : M) :=
  Represents g p (w.col H)
    (outputs (finite g p) raw (matrixAt c g p v hi low) w.col H a₀ w.arg) y

theorem fullDecode (tbl : Certified c g p v d)
    (low : lt a d) (ok : WF a) (small : lt (output a) d)
    (source : Env.At d b w.arg (input a) a₀)
    (rep : ImageAt w v hi low a₀ y)
    (track : Following w y (output a) (num 1) u j)
    (z₁ : Env.At d b u.arg (num 1) z) (var : lt (num 0) d)
    (edge : lt (Names.holds (num 0) (input a)) d)
    (mem : presentIn p raw (u.col (num 0)) z (P.push j y)) :
    ∃ o, Alt (num 0) u o ∧
      (verdict c g p v hi (Names.holds (num 0) (input a))).pos o ∧
      (verdict c g p v hi a).pos o := by
  have q := Env.Good.ok w.valid source
  obtain ⟨x,z',hit,same⟩ := fullReadImage rep (le_of_lt (affordable hi low)) q
    track.edge track.row track.fits mem
  obtain ⟨m,i,f,k,n,fv,f₀,f₁,yes⟩ := hit
  let w' : Assign c g p d := ⟨u.col,u.time,f,u.bound,u.src,u.front,fv⟩
  have own := (matrixAt_iff (v := v) hi low w').mp yes
  have ox := fv.ok f₀
  obtain ⟨e,ev,r,x₀⟩ := Env.install (finite g p) u.valid var ox
  let o : Assign c g p d := ⟨u.col,u.time,e,u.bound,u.src,u.front,ev⟩
  have t : Alt (num 0) u o := ⟨rfl,rfl,r⟩
  have keep := track.kept _ (indices a).first (inputNe a) _ source
  have atA := (r _ (indices a).second _).mp keep
  refine ⟨o,t,fullEdge (w := o) tbl hi edge x₀ atA m,?_⟩
  exact (fullAlign (w' := w') tbl hi low ok small track t x₀ z₁ rfl rfl k n f₀ f₁
    (fullSelf g p (oldOk g ox)) same).mpr own

#print axioms fullDecode
end LTF.TOP3.Command.Heredity.Expiry