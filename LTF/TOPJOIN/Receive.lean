import LTF.TOPJOIN.Send

/-! A triggered inverse request reads the hidden preimage, then
reserves a name for it. Its shifted name will be installed when
that later price is reached. -/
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

theorem receive (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) (lo : lt (backward i) k)
    (free : ∀ x, CoreSlot (backward i) x → Keeps B x)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w) (seed : Seed R w)
    (all : kept (verdict c g p v hi) (backward i) w.point) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Receiving v hi f i y := by
  rw [fourSteps] at path
  obtain ⟨o,u,t⟩ := Pinned.Step.split path
  obtain ⟨z,m,n⟩ := Pinned.Step.split t
  have old := seed.later u
  have start := B.stable m (B.stable u ok)
  rcases observeDecision tbl hi (backwardOld i) lo room all u with bad|good
  · exact ⟨z,last,n,start,.inl (bad.later m)⟩
  obtain ⟨X,Y,r₁,r₂,yes⟩ := good
  rw [r₂.unique old.2.2.2.2] at yes
  obtain ⟨x,t,b,c₀,items⟩ := readBundle old r₁ yes
  have later := items.later old.2.2.2.1.ok old.2.2.2.2.ok
    (afterStep m) (z.point.front.bound (zero_le _))
  have q := later.2.2.2
  obtain ⟨y,v,pay,preserved,init,ins⟩ :=
    insertThree width lo (old.later m) n start free q.1.1 q.1.2.2.1 q.2.1.2.2.1
  have l := lt_trans (addressLeft (y := graph) (tag := 1) (x := i)) (backwardOld i)
  refine ⟨y,v,pay,preserved,.inr
    ⟨x,t,X,b,c₀,_,_,ins.slot₀,ins.earlier l (r₁.later m),ins.slot₁,ins.slot₂,
      init.2.2.2.1,init.2.2.2.2,?_⟩⟩
  rw [ins.col,ins.same,m.2.2]
  exact later

theorem graphSkip (a : ∀ x, i ≠ pair (num 6) x) : GraphEvent v hi f i w :=
  ⟨fun _ e => (a _ e).elim,fun _ e => (a _ e).elim⟩

theorem graphRun (tbl : Certified c g p v d) (hi : lt d H)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) (lo : lt i k)
    (free : ∀ x, CoreSlot i x → Keeps B x)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w) (seed : Seed R w)
    (all : kept (verdict c g p v hi) i w.point) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ GraphEvent v hi f i y := by
  by_cases a : ∃ x, i = forward x
  · obtain ⟨x,rfl⟩ := a
    obtain ⟨y,z,t,s,v⟩ := send tbl hi room width lo free path ok seed all
    refine ⟨y,z,t,s,?_,fun i e => (separatedEvents _ _ e).elim⟩
    intro i h
    rw [← forwardUnique h]
    exact v
  by_cases b : ∃ x, i = backward x
  · obtain ⟨x,rfl⟩ := b
    obtain ⟨y,z,t,s,v⟩ := receive tbl hi room width lo free path ok seed all
    refine ⟨y,z,t,s,fun i e => (a ⟨i,e⟩).elim,?_⟩
    intro i h
    rw [← backwardUnique h]
    exact v
  obtain ⟨y,m,t⟩ := Pinned.Step.split path
  exact ⟨y,last,t,B.stable m ok,fun i e => (a ⟨i,e⟩).elim,fun i e => (b ⟨i,e⟩).elim⟩

#print axioms graphRun
end LTF.TOPJOIN
