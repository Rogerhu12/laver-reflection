import LTF.TOP3.ColumnCompile
import LTF.TOP3.CommandWire
import LTF.TOP3.OrbitOrigin

/-! Logical transport on the actual finite sign table. A proof on
this tape cannot have a negative sign at the initial address once
its occurring nonlogical origins have been validated. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}
open LTF.B (Fm nm nm_free succAt succAt_free)
open LTF.B.Internal (expr)
open LTF.B.HeadCheck (Runs satGraph numCons)
open LTF.TOP3.Register (Has enclose)
variable {c : Chain T h H l X}

open LTF.I.References (Checked)

theorem transport (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
    (hd : lt d H) :
    Transport d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) (edit p d).under where
  raw := fun _ h w q => checkedOff g hd h w q
  compiled := fun ρ x a _ h q k => positiveOff g hd h (template g hd ρ k x a q h)
  rename := fun hx hy ha hu he w ok k => checkedRename g hd hx hy ha hu he w ok k

theorem withTransport (c : Chain T h H l X) (p : Finite P b) (u : Membership P m)
    (hd : lt d H) :
    ∃ v, Command.Good c.series (edit p d) (atom c.series d b m) v d ∧
      Logic d (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (edit p d).under ∧
      Transport d (Test.top (Point.frame c.series (slots p d)))
        (tests c.series (slots p d) v hd) (edit p d).under := by
  obtain ⟨v,g,k⟩ := tables c p u hd
  exact ⟨v,g,k,transport g hd⟩

theorem initial (L : Series T h H l) (P : Slots T h M)
    (len : le d l) (a : P.ok (L.col (num 0) (num 0)) x) :
    Inside L P d (num 0) (num 0) x := by
  have src := L.front (num 0) (zero_le _)
  have dst := L.front d len
  unfold Inside
  rw [zero_add,T.atZero (le_of_lt dst.top),T.atZero (le_of_lt (src.bound (zero_le _)))]
  exact ⟨len,Row.zero T src.base,dst.top,a⟩

theorem noReject {q : M}
    (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
    (hd : lt d H)
    (k : Logic d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) (edit p d).under)
    (zf : Origin d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) 7)
    (scheme : Origin d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) 8)
    (ok : Checked d q) (len : le d l)
    (a : Good P d b (c.series.col (num 0) (num 0)) x) :
    ¬ Neg v q (addr (num 0) (num 0) x) := by
  have f := ((g.listed hd).iff_valid d q).mp (onTape k (transport g hd) zf scheme ok)
  exact fun n => f _ _ _ (initial c.series (slots p d) len a) ⟨Wire.checkedLow ok,n⟩

#print axioms transport
#print axioms withTransport
#print axioms noReject
end LTF.TOP3.Command.Env
