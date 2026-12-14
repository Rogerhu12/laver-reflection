import LTF.TOP3.ColumnInduction
import LTF.TOP3.CommandCases

/-! Return from aligned table addresses to the two original
worlds. For instantiation both worlds have the same source row,
time, and column. Equality substitution also uses the old world. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v i j a u x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {m : M → M → M → Prop} {R : M → M → Prop}

section
variable {read : M → M → Prop}
variable (g : Command.Good L (edit p d) read v d)
  (hd : lt d H)
include g hd

theorem positiveOffBy (h : lt a d) (r : Relates L (slots p d) v (Off d b x) a a) :
    Unchanged (Test.top (Point.frame L (slots p d)))
      ((edit p d).under x) (tests L (slots p d) v hd a) := by
  intro w u _ ch _ yes
  obtain ⟨time,col,off⟩ := ch
  obtain ⟨j,row,src⟩ := w.src
  have dst : u.col = image T j (L.col u.time) := by rw [← time,← col,src]
  have l := le_of_lt (affordable hd h)
  have mu := u.active l row dst
  have hit := (g.pos hd h w row src).mp yes
  apply (g.pos hd h u row dst).mpr
  rw [← time] at mu ⊢
  exact (r.2 _ _ _ _ (w.active l row src) mu off).mp hit

end

variable (g : Command.Good L (edit p d) (atom L d b m) v d)
  (hd : lt d H)
include g hd

theorem positiveOff (h : lt a d) (r : Relates L (slots p d) v (Off d b x) a a) :
    Unchanged (Test.top (Point.frame L (slots p d)))
      ((edit p d).under x) (tests L (slots p d) v hd a) := by
  intro w u a c f y
  exact positiveOffBy g hd h r a c f y

theorem negativeRename (hx : lt x d) (hy : lt y d) (ha : lt a d) (hu : lt u d)
    (he : lt (equal x y) d)
    (r : Relates L (slots p d) v (Rename d b x y) a u) :
    Substitutes (Test.top (Point.frame L (slots p d))) (edit p d).under
      (tests L (slots p d) v hd) x y a u := by
  intro w _ no
  obtain ⟨j,row,src⟩ := w.src
  have hit := (g.negative hd hu w row src).mp no
  have neg := Relates.negative g hd (carryRename p d x y) ha hu r
  have l := succ_le_of_lt (affordable hd ha)
  have atW := w.active l row src
  have ok : Good P d b (w.col (num 0)) w.arg := w.valid
  obtain ⟨e,valid,k⟩ := renamed p ok hx hy
  let z : Point L (slots p d) := ⟨w.col,w.time,e,w.bound,w.src,w.front,valid⟩
  have atZ := z.active l row src
  refine ⟨z,⟨rfl,rfl,k.1.symm⟩,trivial,?_,?_⟩
  · apply (g.negative hd ha z row src).mpr
    exact (neg _ _ _ _ atZ atW k).mpr hit
  intro equalAt
  have pos := (g.pos hd he w row src).mp equalAt
  obtain ⟨q,i,t⟩ := (eqAt g he (w.active (le_of_lt (affordable hd he)) row src)).mp pos
  have same : Rename d b x y w.arg w.arg := by
    refine ⟨fun _ _ _ => Iff.rfl,?_⟩
    intro z
    exact ⟨fun a => by rw [ok.unique a i]; exact t,
      fun a => by rw [ok.unique a t]; exact i⟩
  exact (g.negative hd ha w row src).mpr ((neg _ _ _ _ atW atW same).mpr hit)

end LTF.TOP3.Command.Env

namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b X v a u x y : M}
  {T : Table s t} {P : Slots T h M} {p : Finite P b}
  {m : M → M → M → Prop} {c : Chain T h H l X}
variable (g : Command.Good c.series (edit p d) (atom c.series d b m) v d)
  (hd : lt d H)
include g hd

theorem checkedOff (h : lt a d) (w : WF a) (q : Absent x a) :
    Unchanged (Test.top (Point.frame c.series (slots p d)))
      ((edit p d).under x) (tests c.series (slots p d) v hd a) :=
  positiveOff g hd h (noMention g hd x a h w (Run.quiet q))

theorem checkedRename (hx : lt x d) (hy : lt y d) (ha : lt a d) (hu : lt u d)
    (he : lt (equal x y) d) (w : WF a) (ok : Safe x y a) (k : Subst x y a u) :
    Substitutes (Test.top (Point.frame c.series (slots p d))) (edit p d).under
      (tests c.series (slots p d) v hd) x y a u :=
  negativeRename g hd hx hy ha hu he
    (substituted g hd x y a ha w ok u ((Run.substIff ..).mp k) hu)

#print axioms checkedOff
#print axioms checkedRename
end LTF.TOP3.Command.Env
