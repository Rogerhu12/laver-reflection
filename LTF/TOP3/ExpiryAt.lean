import LTF.TOP3.LookInvariant
import LTF.TOP3.ExpiryFamily

/-! A stored family can be read at every visible comparison
index. This uses the actual representatives produced by collection. -/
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

variable {Q : M → M → Prop}

theorem Represents.read (rep : Represents g p E Q y) (coded : J.Readable)
    (lo : le n N) (seen : Seen c.series (spanSize n) C)
    (row : Row T h j) (size : le (T.action j (S E)) (C (num 0)))
    (small : ∀ i z, Q i z → (slots g p).ok (T.action i E) z)
    (ok : (slots g p).ok (C (num 0)) x) :
    (J.mem n).holds (x,P.push j y) C ↔
      ∃ z, Q j z ∧ (J.level n).holds (x,z) C := by
  have lim := (seen.front (J.low lo)).bound (zero_le _)
  have valid := (slots g p).extend
    ((slots g p).valid rep.1 row (lt_of_le_of_lt size lim)) size lim
  have k := le_trans (T.act_mono (le_of_lt (lt_succ_self E))) size
  have linked {z w : M} (a : Q j z) (b : raw (C (num 0)) w (P.push j y))
      (r : Mirror p raw rank (C (num 0)) z w) : Linked g p (C (num 0)) z w :=
    ⟨(slots g p).extend (small j z a) k lim,rows.member valid b,r⟩
  obtain ⟨left,right⟩ := rep.2 j _ row size lim
  constructor
  · rintro ⟨w,b,q⟩
    obtain ⟨z,a,r⟩ := right w b
    exact ⟨z,a,(agreesLevels coded lo (J.low lo) seen (linkedSelf ok)
      (linked a b r)).mpr q⟩
  rintro ⟨z,a,q⟩
  obtain ⟨w,b,r⟩ := left z a
  exact ⟨w,b,(agreesLevels coded lo (J.low lo) seen (linkedSelf ok)
    (linked a b r)).mp q⟩

theorem Represents.accept (rep : Represents g p E Q y) (coded : J.Readable)
    (lo : le n N) (seen : Seen c.series (spanSize n) C)
    (row : Row T h j) (size : le (T.action j (S E)) (C (num 0)))
    (small : ∀ i z, Q i z → (slots g p).ok (T.action i E) z)
    (hit : Q j x) : (J.mem n).holds (x,P.push j y) C := by
  have low := le_trans (T.act_mono (le_of_lt (lt_succ_self E))) size
  have ok := (slots g p).extend (small j x hit) low ((seen.front (J.low lo)).bound (zero_le _))
  exact (rep.read coded lo seen row size small ok).mpr ⟨x,hit,J.refl lo seen ok⟩

theorem outputsSmall (f : Front s h H F)
    (hit : outputs (finite g p) raw A F H a e j x) :
    (slots g p).ok (T.action j (F H)) x := by
  have o := outputsLow hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := hit
  exact (slots g p).extend o (T.act_mono (f.mono (zero_le _) (le_refl _))) q.2.1

#print axioms Represents.read
end LTF.TOP3.Command.Heredity.Expiry
