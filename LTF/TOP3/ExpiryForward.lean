import LTF.TOP3.ExpiryAt

/-! A positive membership answer at the later column supplies a
source member, the matrix with both original variables installed,
and the comparison to the queried output. -/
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

def Evaluated (p : Env.Finite P b) (raw : Tri M) (B : Prefix (Env.slots p d) r)
    (C : M → M) (a e x y : M) :=
  raw (C (num 0)) x a ∧ ∃ i f, Env.Off d b (num 1) e i ∧ Env.Off d b (num 0) i f ∧
    Env.Good P d b (C (num 0)) f ∧ Env.At d b f (num 0) x ∧ Env.At d b f (num 1) y ∧
    B.holds f C

theorem readImage (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (coded : J.Readable) (lo : le n N) (hr : le r H)
    (o : (slots g p).ok (F (num 0)) a)
    (seen : Seen c.series (spanSize n) G)
    (edge : Edge T h H (image T j F) G)
    (row : Row T h j) (size : le (T.action j (S (F H))) (G (num 0)))
    (ok : (slots g p).ok (G (num 0)) z)
    (hit : (J.mem n).holds (z,P.push j y) G) :
    ∃ x u, Evaluated (finite g p) raw A G (P.push j a)
      ((Env.slots (finite g p) d).push j e) x u ∧ (J.level n).holds (z,u) G := by
  obtain ⟨u,t,eq⟩ := (rep.read coded lo seen row size
    (fun _ _ h => outputsSmall front h) ok).mp hit
  obtain ⟨_,i,f,x,rfl,c₁,c₀,g₀,g₁,⟨_,sm,b⟩,_,_,v,test⟩ := t
  have low := le_of_lt (edge.before (zero_le _) (zero_le _))
  have lim := edge.dst.bound (zero_le _)
  exact ⟨x,u,⟨rows.up ((slots g p).valid o row sm) low lim b,i,f,c₁,c₀,
    (Env.slots (finite g p) d).extend v low lim,g₀,g₁,A.along hr edge v test⟩,eq⟩

#print axioms readImage
end LTF.TOP3.Command.Heredity.Expiry
