import LTF.TOP3.DigitGraph
import LTF.TOP3.DigitTurn

/-! Read at level m the set of indices whose graph test was stored
at level n, including the original ordered pair. The two levels
are independent. -/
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

open Relative (Relation slice)
open Relative.Assembly (box packed packedPair pushPair Member Reads)
open LTF.H6.Names (mem)
variable {f : M → M} {r a : M} {A : Relation (slots g p) r}
  {chain : Chain T h H l X}

theorem graphRead
    (ch : Chosen g p (F (num 0)) (F H) (query (J.mem n) f F H a) y)
    (lo : le m N) (l : le n N) (seen : Seen L (spanSize m) C)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S (F H))) (C (num 0)))
    (hit : (J.mem m).holds (x,P.push j y) C) :
    ∃ i z, Fits (T.action j (F (num 0))) i ∧
      Fits (T.action j (F (num 0))) (f i) ∧
      Ok s (C (num 0)) z ∧ pairAt f i z ∧
      (J.mem n).holds (z,P.push j a) C ∧ (J.level m).holds (x,beta i) C := by
  obtain ⟨i,fit,⟨_,z,_,⟨_,rfl⟩,ok,v,rfl,_,_,o,yes⟩,eq⟩ :=
    (ch.read (J := J) lo seen row size).mp hit
  have h := le_of_lt (edge.before (zero_le _) (zero_le _))
  exact ⟨i,z,fit,(pairFits ok v).2,
    ⟨edge.dst.bound (zero_le _),ok.2.mono h h⟩,v,
    packedPair.mp ((packed (J.mem n)).along (J.low l) edge o yes),eq⟩

theorem graphReturn
    (ch : Chosen g p (F (num 0)) (F H) (query (J.mem n) f F H a) y)
    (base : lt (num 0) h) (lo : le m N) (seen : Seen L (spanSize m) C)
    (row : Row T h j) (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S (F H))) (C (num 0)))
    (hi : lt u H) (hr : le (spanSize n) u) (hm : le (S (spanSize m)) u)
    (old : (slots g p).ok (F (num 0)) a)
    (ok : Ok s (C (num 0)) z) (d : pairAt f i z)
    (yes : (J.mem n).holds (z,P.push j a) C)
    (xok : (slots g p).ok (C (num 0)) x)
    (eq : (J.level m).holds (x,beta i) C) :
    ¬ (J.mem m).deny.holds (x,P.push j y) C := by
  intro no
  obtain ⟨q,k,t⟩ := Relative.returning row edge hi
  have b := (edge.dst.cut (le_of_lt hi)).map t.low
  have v := b.bound (zero_le _)
  have l := le_of_lt (edge.before (zero_le _) (zero_le _))
  have c := (slots g p).extend ((slots g p).valid old row
    (edge.src.bound (zero_le _))) l ok.1
  have pairOK : (box (slots g p)).ok (C (num 0)) (pair z (P.push j a)) :=
    ⟨_,_,rfl,oldPresent g p ok,c⟩
  have fit := (pairFits ok d).1
  have early : Fits (image T k F (num 0)) i := by
    rw [t.agree _ (zero_le _)]
    exact fit
  have digit : Ok s (C (num 0)) (beta i) :=
    ⟨ok.1,Names.ordFits _ (lt_of_lt_of_le base edge.dst.start) fit⟩
  have r : query (J.mem n) f F H a k i :=
    ⟨_,z,_,⟨(t.comp.row t.row row).small,t.agree _ (zero_le _)⟩,ok,d,t.earlier old,
      t.recover (le_of_lt hi) hr pairOK (packedPair.mpr yes)⟩
  have hit := ch.returned row t.row t.comp size v early r
  have mv := (J.level m).move (x := (x,beta i)) (seen.front (J.low lo))
    ⟨xok,oldPresent g p digit⟩ t.row (b.bound (le_trans (le_of_lt (lt_succ_self _)) hm)) eq
  change (J.level m).holds (P.push q x,P.push q (beta i)) (image T q C) at mv
  rw [g.base.step digit t.row v,Names.betaPush base
    (lt_of_le_of_lt edge.dst.start ok.1) t.row i] at mv
  exact no q t.row (b.bound hm) ⟨_,hit,mv⟩

#print axioms graphRead
#print axioms graphReturn
end LTF.TOP3.Command.Heredity.Expiry.Digits
