import LTF.TOP3.DigitQuery

/-! Use the address table of one comparison level to construct
a grade-one set of indices. No new satisfaction table is chosen. -/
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

theorem question (base : lt (num 0) h) (front : Front s h H F)
    (old : (slots g p).ok (F (num 0)) a)
    (d : Definable₂ (fun i z => z = beta (f i)))
    (fam : Family (box (slots g p)) (F H) (slice (packed A) F H)) :
    Selection T h (F H) (query A f F H a) where
  defin := queryDef base d fam.defin _
  congr := by
    rintro j k i row w eq ⟨_,z,_,⟨_,rfl⟩,ok,test,rfl,t⟩
    have low := front.mono (zero_le _) (le_refl _)
    have e := (restrictedLocal g p).congr old row w ok.1
      (fun i h => eq i (le_trans h low))
    change P.push j a = P.push k a at e
    rw [eq _ low] at ok
    exact ⟨_,z,_,⟨w.small,rfl⟩,ok,test,e.symm,fam.congr row w eq t⟩
  move := by
    rintro j k q i row w tc sm ⟨_,z,_,⟨_,rfl⟩,ok,test,rfl,t⟩
    have low := front.mono (zero_le _) (le_refl _)
    have sk := lt_of_le_of_lt (T.act_mono low) sm
    have eq := P.mul (oldOk g old) w row tc sk
    rw [tc.action] at sk
    have d := pairMove g base (le_trans front.start
      (T.act_ge (le_of_lt (front.bound (zero_le _))) j)) ok test w sk
    have u := fam.move w tc sm t
    change slice (packed A) F H k
      (Relative.Assembly.pushed (slots g p) q (pair z (P.push j a))) at u
    rw [pushPair] at u
    refine ⟨_,P.push q z,_,⟨(tc.row w row).small,rfl⟩,?_,d.2,eq.symm,u⟩
    rw [tc.action]
    exact d.1

variable {R' : Rows (slots g p) raw} {K' : Look (slots g p) raw}
  {J' : Scale chain.series R' K' N}

theorem chooseGraph (table : J'.Readable) (lo : le n N)
    (df : Definable₂ (fun i z => z = beta (f i)))
    (base : lt (num 1) h) (seen : Seen chain.series H F)
    (top : lt (S (F H)) s) (old : (slots g p).ok (F (num 0)) a) :
    ∃ y, Chosen g p (F (num 0)) (F H) (query (J'.mem n) f F H a) y := by
  obtain ⟨U,d,t⟩ := table
  have read : Reads chain.series (J'.level n) (U n) := by
    intro i j x z o v
    exact t lo o v
  have dp : Definable (Member chain.series raw (U n)) := by
    unfold Definable Member addr
    repeat' first
      | apply app₄ (coordDef chain)
      | apply app₂ d
      | apply R'.dp
      | apply dp_ex
      | apply dp_and
      | apply dp_eq
      | apply dt_pair
      | apply dt_const
      | apply dt_var
  have front := seen.front (le_refl _)
  have fam : Family (box (slots g p)) (F H) (slice (packed (J'.mem n)) F H) := by
    apply Relative.familySlice front (J'.low lo)
    obtain ⟨i,j,l,w,rfl,_⟩ := seen
    exact Relative.sliceDef chain (Relative.Assembly.finite (finite g p))
      (read.member R').rep dp (J'.low lo) l w
  exact selectAt g p base front.start (front.mono (zero_le _) (le_refl _)) top
    (question (lt_trans zero_lt_one base) front old df fam)

#print axioms chooseGraph
end LTF.TOP3.Command.Heredity.Expiry.Digits
