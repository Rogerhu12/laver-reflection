import LTF.TOP3.ColumnRelates

/-! The exact capture cases of the raw substitution program. If a
binder shadows the replaced name its body need not be inspected. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j k q a x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {R : M → M → Prop} {U V U' V' : M → Prop}

open LTF.LA2.Checker
namespace Env
variable {atom : M → M → Prop} {v d b a' w : M} {p : Finite P b}
private theorem nameLow (f : lt (quant w a) d) : lt w d :=
  lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) f

variable (g : Command.Good L (edit p d) atom v d) (hd : lt d H)
include g hd

theorem underOff (f : lt (quant w a) d)
    (m : Relates L (slots p d) v (Off d b x) a a) :
    Relates L (slots p d) v (Off d b x) (quant w a) (quant w a) := by
  have q := carryOff p d x
  have l := lt_trans (Height.sub ..) f
  exact Relates.quantify g hd q f f rfl (projectOff
    (nameLow f) (Relates.negative g hd q l l m))

theorem underShadow (f : lt (quant x a) d) :
    Relates L (slots p d) v (Off d b x) (quant x a) (quant x a) :=
  Relates.quantify g hd (carryOff p d x) f f rfl (shadow L p _ _ _)

theorem underRename (f : lt (quant w a) d) (k : lt (quant w a') d)
    (nx : w ≠ x) (ny : w ≠ y)
    (m : Relates L (slots p d) v (Rename d b x y) a a') :
    Relates L (slots p d) v (Rename d b x y) (quant w a) (quant w a') := by
  have q := carryRename p d x y
  have l := lt_trans (Height.sub ..) f
  have j := lt_trans (Height.sub ..) k
  have b := Relates.negative g hd q l j m
  exact Relates.quantify g hd q f k m.1
    (projectRename (nameLow f) nx ny b)

end Env
#print axioms Env.underOff
#print axioms Env.underRename
#print axioms Env.underShadow
end LTF.TOP3.Command
