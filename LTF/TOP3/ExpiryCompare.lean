import LTF.TOP3.ExpiryTwin

/-! Read the collection at the common compressed column. One
value has a stored representative and the row image of that value
retains the original negative answer. -/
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

open Relative (Return)
variable {B : Relation (slots g p) l}

theorem shiftedRelation (f : Front s h R C) (e : Front s h R G)
    (hl : le l R) (o : (slots g p).ok (C (num 0)) x)
    (a : (slots g p).ok (C (num 0)) y)
    (row : Row T h q) (t : lt (T.action q (C R)) s)
    (agree : ∀ i, le i l → G i = T.action q (C i))
    (h : B.holds (x,y) C) : B.holds (P.push q x,P.push q y) G := by
  have k := (f.map t).bound hl
  exact B.congr (x := (P.push q x,P.push q y)) ((f.map t).cut hl) (e.cut hl)
    ⟨(slots g p).valid o row ((f.map t).bound (zero_le _)),
      (slots g p).valid a row ((f.map t).bound (zero_le _))⟩
    (fun i l => (agree i l).symm) (B.move (x := (x,y)) (f.cut hl) ⟨o,a⟩ row k h)

theorem receivedAt (front : Front s h H F)
    (rep : Represents g p (F H) (outputs (finite g p) raw A F H a e) y)
    (coded : J.Readable) (lo : le n N)
    (L : Return T h H R j q k F G)
    (size : le (T.action j (S (F H))) (G (num 0)))
    (f : Seen c.series (spanSize n) C)
    (eq : C (num 0) = T.action q (G (num 0)))
    (hit : outputs (finite g p) raw A F H a e k z) :
    (J.mem n).holds (z,P.push q (P.push j y)) C := by
  have low : le (T.action k (S (F H))) (C (num 0)) := by
    rw [L.comp.action,eq]
    exact T.act_mono size
  have lim := lt_of_le_of_lt low ((f.front (J.low lo)).bound (zero_le _))
  rw [P.mul (oldOk g rep.1) L.row L.prior L.comp lim]
  exact rep.accept coded lo f (L.comp.row L.row L.prior) low
    (fun _ _ a => outputsSmall front a) hit

#print axioms receivedAt
end LTF.TOP3.Command.Heredity.Expiry
