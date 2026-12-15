import LTF.TOPJOIN.Insert
import LTF.TOPJOIN.Event

/-! A triggered forward request needs one step to read the decision
and three steps for the image. The new pair is already a member
of the original stored graph on that image. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}
variable {B : Test (fieldFrame c.series (finite g p) d)}

theorem fourSteps (n : M) :
    add (num 4) n = add (num 1) (add (num 3) n) := by rw [← add_assoc,← num_add]

theorem send (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) (lo : lt (forward i) k)
    (free : ∀ x, CoreSlot (forward i) x → Keeps B x)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w) (seed : Seed R w)
    (all : kept (verdict c g p v hi) (forward i) w.point) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Sending v hi f i y := by
  rw [fourSteps] at path
  obtain ⟨o,u,t⟩ := Pinned.Step.split path
  obtain ⟨z,m,n⟩ := Pinned.Step.split t
  have old := seed.later u
  have start := B.stable m (B.stable u ok)
  rcases observeDecision tbl hi (forwardOld i) lo room all u with bad|good
  · exact ⟨z,last,n,start,.inl (bad.later m)⟩
  obtain ⟨X,Y,r₁,r₂,yes⟩ := good
  rw [r₂.unique old.2.2.2.1] at yes
  obtain ⟨t,a,b,c₀,items⟩ := storeBundle old m r₁ yes
  have q := items.2.2.2
  obtain ⟨y,v,pay,preserved,init,ins⟩ :=
    insertThree width lo (old.later m) n start free q.1.2.2.1 q.2.1.2.2.1 q.2.2.2.2.1
  have l := lt_trans (addressLeft (y := lower) (tag := 1) (x := i)) (forwardOld i)
  refine ⟨y,v,pay,preserved,.inr
    ⟨X,t,a,b,c₀,_,_,ins.earlier l (r₁.later m),ins.slot₂,ins.slot₀,ins.slot₁,
      init.2.2.2.1,init.2.2.2.2,?_⟩⟩
  rw [ins.col,ins.same]
  exact items

#print axioms send
end LTF.TOPJOIN
