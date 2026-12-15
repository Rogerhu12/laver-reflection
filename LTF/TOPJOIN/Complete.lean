import LTF.TOPJOIN.PayWindow

/-! Read the single selected mask on the final pinned assignment.
The suffix is long enough both to transport signs and to keep the
original obstruction. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
open LTF.TOP2
variable (J : Core L p d k v hd) (A : Extra L p d k v hd)

theorem scoreAt (g : Good L (Env.edit p d) atom v d)
    (room : le (fresh k) d)
    {r : Site L p d} (rw₀ : Pinned.Step (num 1) r w)
    (wo : Pinned.Step (num 1) w o) (tail : Pinned.Step n o last)
    (all : kept (tests L (Env.slots p d) v hd) k r.point) :
    ∃ u, Score atom v hd k n u w.point o.point last.point := by
  let Y := tests L (Env.slots p d) v hd
  have df : Definable (fun i => PosRow v d b i (code o)) :=
    app₂ (posDef v d b) (dt_var 0) (dt_const (code o))
  obtain ⟨u,bound,bits⟩ := comprehension df k
  have atO (i : M) (hi : lt i k) : bit u i ↔ yes Y i o.point :=
    (bits i hi).trans (posAt g hd room o.row o.col hi)
  have step {i} {x y : Site L p d} (m : Pinned.Step (num 1) x y)
      (h : yes Y i x.point) : yes Y i y.point :=
    fun q e t => (Y q).pos.stable (atStep e m.forget) (h q e t)
  have neg {i} (h : no Y i w.point) : no Y i o.point := by
    obtain ⟨q,e,rfl,h⟩ := h
    exact ⟨q,e,rfl,(Y q).neg.stable (atStep e wo.forget) h⟩
  have split (i : M) (hi : lt i k) : yes Y i w.point ∨ no Y i w.point :=
    (all.2 i hi).imp (step rw₀) (recover g hd room i hi rw₀.forget)
  have atW (i : M) (hi : lt i k) : bit u i ↔ yes Y i w.point := by
    refine ⟨fun h => ?_,fun a => (atO i hi).mpr (step wo a)⟩
    exact (split i hi).resolve_right (fun h' =>
      noClash Y i hi o.point ((atO i hi).mp h) (neg h'))
  have offW (i : M) (hi : lt i k) : ¬ bit u i ↔ no Y i w.point :=
    ⟨fun f => (split i hi).resolve_left (fun a => f ((atW i hi).mpr a)),
      fun n p => noClash Y i hi w.point ((atW i hi).mp p) n⟩
  have offO (i : M) (hi : lt i k) : ¬ bit u i ↔ no Y i o.point :=
    ⟨fun f => neg ((offW i hi).mp f),fun n p => noClash Y i hi o.point ((atO i hi).mp p) n⟩
  refine ⟨u,g,room,wo.forget,tail.forget,bound,
    fun i hi => ⟨atW i hi,offW i hi⟩,fun i hi => ⟨atO i hi,offO i hi⟩,?_⟩
  intro i hi
  refine ⟨fun f => ?_,fun n p => askClash g hd room i hi o.point ((atO i hi).mp p) n⟩
  apply (counter Y i).stable wo.forget
  apply (counter Y i).stable rw₀.forget
  exact (all.2 i hi).resolve_left (fun a => f ((atW i hi).mpr (step rw₀ a)))

theorem sufficient (n : M) :
    le (add (num 1) (add (num 1) (add (num 3) n)))
      (mul (num 11) (add (num 6) n)) := by
  rw [← add_assoc,← add_assoc,← num_add,← num_add]
  exact le_trans (add_le_add_right (le_of_lt (num_lt.mpr (by decide))) _)
    (le_mul_of_pos_left (num_lt.mpr (by decide)) _)

variable {chain : Chain T h H l X}

theorem completed (J : Core chain.series p d k v hd) (A : Extra chain.series p d k v hd)
    (g : Good chain.series (Env.edit p d) atom v d)
    (extra : lt (S d) H) (room : le (fresh k) d)
    (start : ∃ w z, priced (add k (add (num 6) n)) w z ∧ lt (num 3) w.point.time ∧ J.init w) :
    ∃ (u : M) (w z y last : Site chain.series p d),
      Score atom v hd k n u w.point z.point last.point ∧
      Pinned.Step (num 1) w z ∧ Pinned.Step (num 3) z y ∧
      Pinned.Step n z last ∧ paid J A k z := by
  obtain ⟨r,v,run,t⟩ := finishPaid J A g extra room start
  obtain ⟨endPt,short,_⟩ := Frame.cut (F := fieldFrame chain.series p d) run (sufficient n)
  obtain ⟨w,rw₀,rem⟩ := Pinned.Step.split short
  obtain ⟨z,wz,tail⟩ := Pinned.Step.split rem
  obtain ⟨y,zy,_⟩ := Pinned.Step.split tail
  obtain ⟨last,zl,_⟩ := Pinned.Step.split (n := n) (m := num 3)
    (by rw [add_comm]; exact tail : Pinned.Step (add n (num 3)) z endPt)
  obtain ⟨u,score⟩ := scoreAt g room rw₀ wz zl t.2.2
  exact ⟨u,w,z,y,last,score,wz,zy,zl,(paid J A k).stable wz ((paid J A k).stable rw₀ t)⟩

#print axioms completed
end LTF.TOPJOIN
