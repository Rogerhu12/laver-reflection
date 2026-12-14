import LTF.TOP3.ExpiryForward

/-! Move both entries, the parameter tuple and the matrix by one
row. The input membership is transported at the same time. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through Seen Scale spanSize)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
variable {H L N d a E X f e U R : M} {F G : M → M}
  {A : Prefix (Env.slots (finite g p) d) r}
  {rows : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {c : Chain T h H L X} {J : Scale c.series rows K N}

variable {w : Env.Finite P b} {B : Prefix (Env.slots w d) r}

theorem Evaluated.move (b : Rows P raw) (f : Front s h R C)
    (hr : le r R) (o : P.ok (C (num 0)) a)
    (hit : Evaluated w raw B C a e x y)
    (row : Row T h j) (lim : lt (T.action j (C R)) s) :
    Evaluated w raw B (image T j C) (P.push j a)
      ((Env.slots w d).push j e) (P.push j x) (P.push j y) := by
  obtain ⟨m,i,t,u,v,q,k,z,yes⟩ := hit
  have size := (f.map lim).bound (zero_le _)
  exact ⟨b.move o row size m,_,_,Env.Off.act w u j,Env.Off.act w v j,
    Env.valid w q row size,Env.moved w q row size k,Env.moved w q row size z,
    B.move (f.cut hr) q row ((f.map lim).bound hr) yes⟩

theorem Evaluated.congr (hit : Evaluated w raw B C a e x y)
    (f : Front s h r C) (l : Front s h r G) (eq : ∀ i, le i r → C i = G i) :
    Evaluated w raw B G a e x y := by
  obtain ⟨m,i,t,u,v,q,k,z,yes⟩ := hit
  have a := B.congr f l q eq yes
  rw [eq _ (zero_le _)] at m q
  exact ⟨m,i,t,u,v,q,k,z,a⟩

theorem Evaluated.later (b : Rows P raw) (edge : Edge T h H C G)
    (hr : le r H) (o : P.ok (C (num 0)) a)
    (hit : Evaluated w raw B C a e x y) : Evaluated w raw B G a e x y := by
  obtain ⟨m,i,t,u,v,q,k,z,yes⟩ := hit
  have low := le_of_lt (edge.before (zero_le _) (zero_le _))
  have size := edge.dst.bound (zero_le _)
  exact ⟨b.up o low size m,i,t,u,v,(Env.slots w d).extend q low size,k,z,B.along hr edge q yes⟩

theorem recoverOutput (l : Relative.Return T h H R j q k F G)
    (hr : le r R) (high : le R H) (o : P.ok (F (num 0)) a)
    (old : (Env.slots w d).ok (F (num 0)) e)
    (hit : Evaluated w raw B G (P.push j a) ((Env.slots w d).push j e) x y) :
    outputs w raw B F H a e k y := by
  obtain ⟨m,i,t,u,v,b,k₀,k₁,yes⟩ := hit
  refine ⟨_,i,t,x,l.earlier old,u,v,k₀,k₁,⟨l.comp.row l.row l.prior,?_,?_⟩,
    l.recover high hr b yes⟩
  · change lt (image T k F (num 0)) s
    rw [l.agree _ (zero_le _)]
    exact l.edge.dst.bound (zero_le _)
  change raw (image T k F (num 0)) x (P.push k a)
  rw [l.agree _ (zero_le _),l.earlier o]
  exact m

#print axioms Evaluated.move
#print axioms recoverOutput
end LTF.TOP3.Command.Heredity.Expiry
