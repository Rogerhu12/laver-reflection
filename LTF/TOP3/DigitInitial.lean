import LTF.TOP3.DigitView
import LTF.TOP3.LookNumeral

/-! No admissible path length separates the unfiltered row
from the first limit block. The return row is needed even when
the number at the queried position is already available. -/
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

abbrev Complete (g : Graded P raw rank s) (p : Env.Finite P b)
    (U E y : M) := Chosen g p U E (fun _ _ => True) y

theorem always (T : Table s t) (h E : M) :
    Selection T h E (fun _ _ => True) :=
  fixed T h E (D := fun _ => True) (by
    have e : (fun _ : M => True) = (fun x : M => x = x) := by
      funext x
      exact propext ⟨fun _ => rfl,fun _ => trivial⟩
    rw [e]
    exact dp_eq (dt_var 0) (dt_var 0))

theorem openPath (K : Look (slots g p) raw)
    (o : (slots g p).ok u y) (base : lt (num 1) h)
    (b : le h u) (t : lt u s) (fit : Fits u i)
    (hit : raw u (beta i) y) : K.test u y i := by
  have f : Ok s u (beta i) := ⟨t,Names.ordFits _
    (lt_of_lt_of_le (lt_trans zero_lt_one base) b) fit⟩
  rcases zero_or_succ i with rfl|⟨m,rfl⟩
  · exact K.zero o
  exact (K.step o).mpr ⟨_,hit,(K.betaTest (restrictedOrigin g p) f m).mpr
    (le_of_lt (lt_succ_self _))⟩

theorem initialAt (K : Look (slots g p) raw) (a : Complete g p (F (num 0)) E y)
    (base : lt (num 1) h) (row : Row T h j)
    (edge : Edge T h H (image T j F) C)
    (size : le (T.action j (S E)) (C (num 0)))
    (high : le (S (num 0)) H) :
    K.initial.holds (omega M,P.push j y) C := by
  intro q w lim
  obtain ⟨k,co⟩ := compose T q j
  obtain ⟨e,sz⟩ := projected edge size high lim co
  have t := e.dst.bound (zero_le _)
  have b := e.dst.start
  have m := edge.dst.bound (zero_le _)
  have v := moveOmega g base edge.dst.start m w t
  have f := P.mul a.row.1 w row co (lt_of_le_of_lt sz t)
  have r := co.row w row
  have o := (slots g p).extend ((slots g p).valid a.ok r
    (lt_of_le_of_lt sz t)) sz t
  change K.gap (image T q C (num 0)) (P.push q (omega M)) (P.push q (P.push j y)) ∨
    K.gap (image T q C (num 0)) (P.push q (P.push j y)) (P.push q (omega M)) → False
  rw [v,f]
  rintro (⟨i,fit,_,no⟩|⟨i,fit,_,no⟩)
  · obtain ⟨p',r',m',hit⟩ := Chosen.turn a (always T h E) r e sz
      (lt_succ_self _) fit trivial
    have l := T.act_ge (le_of_lt t) p'
    exact no p' r' m' (openPath K ((slots g p).valid o r' m') base
      (le_trans b l) m' (fit.mono l) hit)
  have ok := oldPresent g p (oldOmega base b t)
  exact K.noHit ok t b no (openPath K ok base b t fit
    ((readOmega g base b t).mpr ⟨_,rfl,fit⟩))

#print axioms initialAt
end LTF.TOP3.Command.Heredity.Expiry.Digits
