import LTF.TOPNEAR.Joint
import LTF.TOPJOIN.Graph
import LTF.TOPJOIN.Segments

/-! The three types of core price have disjoint tags. At a graph
price its orientation selects between sending and receiving. Earlier
image decisions already include the requested segment. -/
namespace LTF.TOPJOIN.Joint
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
  {N : Neighbor c g p d k v hi} {B : Test (fieldFrame c.series (finite g p) d)}

theorem advance (R : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (tbl : Certified c g p v d) (room : le (fresh k) d) (width : le (pair (num 20) k) d)
    (r : lt i k) (free : ∀ x, CoreSlot i x → Keeps B x)
    (path : Pinned.Step (add (num 4) n) w last) (ok : B w)
    (seed : Seed R w) (prev : ∀ a, lt a i → post R N a w)
    (signs : kept (verdict c g p v hi) i w.point) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ post R N i y := by
  by_cases image : ∃ x, i = shift x
  · obtain ⟨x,rfl⟩ := image
    have hold : Keeps B (shift x) := freeAt ⟨x,.inl rfl⟩ free
    obtain ⟨y,z,t,b,a⟩ := shifted r room hold path ok R
    refine ⟨y,z,t,b,?_,N.skip (differentTag (by decide : 1 ≠ 5) x),
      graphSkip (differentTag (by decide : 1 ≠ 6) x)⟩
    intro x' eq
    rw [← (pair_inj eq).2]
    exact a
  have noImage (o : Site c.series (finite g p) d) : Paired f i o :=
    fun x t => (image ⟨x,t⟩).elim
  by_cases tag : ∃ x, i = pair (num 5) x
  · obtain ⟨x,eq⟩ := tag
    have hold : Keeps B i := freeAt ⟨x,.inr eq⟩ free
    obtain ⟨y,z,t,b,a⟩ := N.run r ⟨x,eq⟩ hold path ok (seed.cuts (matched prev)) signs
    refine ⟨y,z,t,b,noImage y,a,graphSkip ?_⟩
    rw [eq]
    exact differentTag (by decide : 5 ≠ 6) x
  obtain ⟨y,z,t,b,a⟩ := graphRun tbl hi room width r free path ok seed signs
  exact ⟨y,z,t,b,noImage y,N.skip (fun x eq => tag ⟨x,eq⟩),a⟩

noncomputable def core (R : Apparatus c.series g p D f)
    (N : Neighbor c g p d k v hi) (tbl : Certified c g p v d)
    (room : le (fresh k) d) (width : le (pair (num 20) k) d) :
    Core c.series (finite g p) d k v hi where
  init := startup R d
  post := post R N
  initDef := seedDef R d
  postDef := written R N tbl room
  initKeep _ e := keepSeed R d e.spare
  startKeep e := keepSeed R d e.spare
  postKeep r t e := keep R N room (lt_trans r t) (Pending.later r e)
  postAux r e := keep R N room r (Pending.aux e)
  postFresh r := keep R N room r (Pending.fresh _)
  advance := advance R N tbl room width

#print axioms advance
#print axioms core
end LTF.TOPJOIN.Joint
