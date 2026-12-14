import LTF.TOP3.DigitRead
import LTF.TOP3.RelativeLocation
import LTF.TOP3.NameEntryLift
import LTF.H6.FiniteGraph

/-! Test a numerical graph at its actual ordered-pair name. Both
coordinates must be available at the same height as this name. -/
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

def pairAt (f : M → M) (i x : M) :=
  G.OP mem (beta i) (beta (f i)) x

theorem pairAtDef (df : Definable₂ (fun i z => z = beta (f i))) :
    Definable₂ (pairAt f) := by
  have e : pairAt f = H6.FiniteGraph.Row (fun i z => z = beta (f i)) := by
    funext i x
    apply propext
    exact ⟨fun a => ⟨_,rfl,a⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  rw [e]
  exact H6.FiniteGraph.rowDef df

theorem pairFits (ok : Ok s u z) (a : pairAt f i z) :
    Fits u i ∧ Fits u (f i) := by
  obtain ⟨b,c⟩ := Names.orderedDepth a ok.2
  exact ⟨b.ordBound.2,c.ordBound.2⟩

theorem pairMove (g : Graded P raw rank s) (base : lt (num 0) h) (low : le h u)
    (ok : Ok s u z) (a : pairAt f i z) (w : Row T h q)
    (lim : lt (T.action q u) s) :
    Ok s (T.action q u) (P.push q z) ∧ pairAt f i (P.push q z) := by
  obtain ⟨b,c⟩ := Names.orderedDepth a ok.2
  have step := (Names.moveOrdered base ok ⟨ok.1,b⟩ ⟨ok.1,c⟩ w lim).mp a
  have top := lt_of_le_of_lt low ok.1
  rw [Names.betaPush base top w i,Names.betaPush base top w (f i)] at step
  rw [g.base.step ok w lim]
  exact ⟨(Names.action base ok w lim).2,step⟩

def query (A : Relation (slots g p) r) (f F : M → M) (H a j i : M) :=
  ∃ u z v, ActionAt T j (F (num 0)) u ∧ Ok s u z ∧ pairAt f i z ∧
    P.push j a = v ∧ slice (packed A) F H j (pair z v)

theorem queryDef (base : lt (num 0) h)
    (df : Definable₂ (fun i z => z = beta (f i)))
    (d : Definable₂ (slice (packed A) F H)) (a : M) :
    Definable₂ (query A f F H a) := by
  have ok : Definable₂ (Ok s) := Names.okDef T base
  unfold Definable₂ query
  repeat' first
    | apply dpActionAt
    | apply app₂ ok
    | apply app₂ (pairAtDef df)
    | apply p.dpPush
    | apply app₂ d
    | apply dp_ex
    | apply dp_and
    | apply dt_pair
    | apply dt_const
    | apply dt_var

#print axioms queryDef
end LTF.TOP3.Command.Heredity.Expiry.Digits
