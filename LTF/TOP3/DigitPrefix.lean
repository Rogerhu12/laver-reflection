import LTF.TOP3.DigitColumn

/-! Read a selected numeral with the fixed parameters of the source
assignment. In the reverse direction a single return row must read
both the prefix and the membership challenge. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Digits
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Family Seen Scale Look spanSize)
open Names (Fits Ok beta)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m U E H l N X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {Q : M → M → Prop} {D : M → Prop} {C : M → M}

variable {F : M → M} {R : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {L : Series T h H l} {J : Scale L R K N}
open Names (omega)
open Relative (spanStep spanStart)

variable {r d e a o : M} {B : Prefix (Env.slots (finite g p) d) r}
open Relative (update slice Return)

theorem readPrefix
    (a : Chosen g p (F (num 0)) (F H) (numbers B F H o e) y)
    (lo : le n N) (seen : Seen L (spanSize n) C)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S (F H))) (C (num 0)))
    (hr : le r H) (hit : (J.mem n).holds (x,P.push j y) C) :
    ∃ i f, Fits (T.action j (F (num 0))) i ∧
      Env.Off d b o ((Env.slots (finite g p) d).push j e) f ∧
      Env.At d b f o (beta i) ∧ Env.Good (slots g p) d b (C (num 0)) f ∧
      B.holds f C ∧ (J.level n).holds (x,beta i) C := by
  obtain ⟨i,fit,⟨_,_,_,_,f,rfl,off,m,_,_,ok,test⟩,eq⟩ :=
    (a.read (J := J) lo seen row size).mp hit
  have l := le_of_lt (edge.before (zero_le _) (zero_le _))
  exact ⟨i,f,fit,off,m,(Env.slots (finite g p) d).extend ok l
    (edge.dst.bound (zero_le _)),B.along hr edge ok test,eq⟩

theorem returnPrefix {f : M}
    (a : Chosen g p (F (num 0)) (F H) (numbers B F H o e) y)
    (base : lt (num 0) h) (lo : le n N) (seen : Seen L (spanSize n) C)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S (F H))) (C (num 0)))
    (hi : lt u H) (hr : le r u) (hm : le (S (spanSize n)) u)
    (old : (Env.slots (finite g p) d).ok (F (num 0)) e)
    (fit : Fits (C (num 0)) i)
    (ok : Env.Good (slots g p) d b (C (num 0)) f)
    (off : Env.Off d b o ((Env.slots (finite g p) d).push j e) f)
    (m : Env.At d b f o (beta i)) (yes : B.holds f C)
    (xok : (slots g p).ok (C (num 0)) x)
    (eq : (J.level n).holds (x,beta i) C) :
    ¬ (J.mem n).deny.holds (x,P.push j y) C := by
  intro no
  obtain ⟨q,k,t⟩ := Relative.returning row edge hi
  have b := (edge.dst.cut (le_of_lt hi)).map t.low
  have c := b.bound (zero_le _)
  have l := edge.dst.bound (zero_le _)
  have digit : Ok s (C (num 0)) (beta i) :=
    ⟨l,Names.ordFits _ (lt_of_lt_of_le base edge.dst.start) fit⟩
  have fit' : Fits (image T k F (num 0)) i := by
    rw [t.agree _ (zero_le _)]
    exact fit
  have z : numbers B F H o e k i := ⟨_,⟨(t.comp.row t.row row).small,rfl⟩,fit',
    t.updated (le_of_lt hi) hr old ok off m yes⟩
  have hit := a.returned row t.row t.comp size c fit' z
  have mv := (J.level n).move (x := (x,beta i)) (seen.front (J.low lo))
    ⟨xok,ok.ok m⟩ t.row (b.bound (le_trans (le_of_lt (lt_succ_self _)) hm)) eq
  change (J.level n).holds (P.push q x,P.push q (beta i)) (image T q C) at mv
  rw [g.base.step digit t.row c,Names.betaPush base
    (lt_of_le_of_lt edge.dst.start l) t.row i] at mv
  exact no q t.row (b.bound hm) ⟨_,hit,mv⟩

#print axioms returnPrefix
end LTF.TOP3.Command.Heredity.Expiry.Digits
