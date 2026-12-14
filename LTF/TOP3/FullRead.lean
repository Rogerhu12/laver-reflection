import LTF.TOP3.FullPremise
import LTF.TOP3.ExpiryCompare

/-! The matching carried by a representative is sufficient to
read its image exactly for the saturated membership relation. -/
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


variable {F G : M → M} {E R : M} {Q : M → M → Prop}

theorem Represents.fullRead (rep : Represents g p E Q y)
    (row : Row T h j) (size : le (T.action j (S E)) i) (lim : lt i s) :
    presentIn p raw i x (P.push j y) ↔ ∃ z, Q j z ∧ Full p raw i x z := by
  obtain ⟨left,right⟩ := rep.2 j _ row size lim
  constructor
  · rintro ⟨w,b,q⟩
    obtain ⟨z,a,r⟩ := right w b
    exact ⟨z,a,Full.chain g q (Full.rev g (Mirror.full g r))⟩
  rintro ⟨z,a,q⟩
  obtain ⟨w,b,r⟩ := left z a
  exact ⟨w,b,Full.chain g q (Mirror.full g r)⟩

theorem fullReadImage (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (hr : le r H) (o : (slots g p).ok (F (num 0)) a)
    (edge : Edge T h H (image T j F) G)
    (row : Row T h j) (size : le (T.action j (S (F H))) (G (num 0)))
    (hit : presentIn p raw (G (num 0)) z (P.push j y)) :
    ∃ x u, Evaluated (finite g p) raw A G (P.push j a)
      ((Env.slots (finite g p) d).push j e) x u ∧ Full p raw (G (num 0)) z u := by
  have lim := edge.dst.bound (zero_le _)
  obtain ⟨u,t,eq⟩ := (rep.fullRead row size lim).mp hit
  obtain ⟨_,i,f,x,rfl,c₁,c₀,g₀,g₁,⟨_,sm,b⟩,_,_,v,test⟩ := t
  have low := le_of_lt (edge.before (zero_le _) (zero_le _))
  exact ⟨x,u,⟨(restrictedRows g p).up ((slots g p).valid o row sm) low lim b,i,f,c₁,c₀,
    (Env.slots (finite g p) d).extend v low lim,g₀,g₁,A.along hr edge v test⟩,eq⟩

theorem fullReceived (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (L : Relative.Return T h H R j q k F G)
    (size : le (T.action j (S (F H))) (G (num 0)))
    (lim : lt (C (num 0)) s) (eq : C (num 0) = T.action q (G (num 0)))
    (hit : outputs (finite g p) raw A F H a e k z) :
    (contains g p).holds (z,P.push q (P.push j y)) C := by
  have low : le (T.action k (S (F H))) (C (num 0)) := by
    rw [L.comp.action,eq]
    exact T.act_mono size
  rw [P.mul (oldOk g rep.1) L.row L.prior L.comp (lt_of_le_of_lt low lim)]
  obtain ⟨i,b,m⟩ := (rep.2 _ _ (L.comp.row L.row L.prior) low lim).1 _ hit
  exact ⟨i,b,Mirror.full g m⟩

#print axioms fullReadImage
#print axioms fullReceived
end LTF.TOP3.Command.Heredity.Expiry