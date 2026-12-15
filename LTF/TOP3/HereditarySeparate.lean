import LTF.TOP3.HereditarySelect

/-! A single set code serves every future row and every assignment
update. The object produced can itself be a parameter in the same
table. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

variable {B : Prefix (Env.slots (finite p d) m) r}

theorem separate (w : Rows P raw) (z : Inherited P raw) (loc : Relative.Local P)
    (f : Front s h H F) (o : (layer p d).ok (F (num 0)) a)
    (orig : (Env.slots (finite p d) m).ok (F (num 0)) e)
    (t : Relative.Family (Env.slots (finite p d) m) (F H) (Relative.slice B F H))
    (hi : lt R H) (mark : le (num 2) R) (hr : le r R)
    (start : le d (S (F H))) (endAt : lt (S (F H)) s) (n : M) :
    ∃ y, Select (finite p d) (members p raw) B F H a n e y := by
  have g := chooseFamily w loc f o orig t n
  obtain ⟨y,c⟩ := g.code p
  have v : (Relative.slots p).ok (S (F H)) y :=
    ⟨succ_le_of_lt f.top,_,_,le_trans f.start (f.mono (zero_le _) (le_refl _)),
      lt_succ_self _,g,c⟩
  refine ⟨add b y,(fresh p).mpr ⟨start,endAt,v⟩,?_⟩
  intro j G row edge
  have size := edge.dst.bound (zero_le _)
  have low : le d (G (num 0)) :=
    le_trans start (succ_le_of_lt (lt_of_le_of_lt (T.act_ge (le_of_lt f.top) j) edge.sep))
  constructor
  · change ok p d _ (push p j (add b y))
    rw [pushNew,fresh]
    exact ⟨low,size,g.live p c f row edge⟩
  intro u x valf off atX
  constructor
  · intro hit
    change members p raw _ x (push p j (add b y)) at hit
    rw [pushNew,membersNew] at hit
    have read := (g.observed p c row edge.src.top).mp hit
    exact earlierRead (rows p d w) o edge (le_trans hr (le_of_lt hi)) valf off atX read
  exact selectedReply w z o orig row edge hi mark hr g c valf off atX

theorem tapeSelect {u : Chain T h H l X} {atom : M → M → Prop}
    (v : Point u.series (Env.slots (finite p d) m))
    (w : Rows P raw) (z : Inherited P raw) (loc : Relative.Local P)
    (o : (layer p d).ok (v.col (num 0)) a) (n : M)
    (start : le d (S (v.col H))) (endAt : lt (S (v.col H)) s)
    (t : Good u.series (Env.edit (finite p d) m) atom e m)
    (hi : lt m H) (mark : le (num 2) m) (c : M) (hc : lt c m) :
    ∃ y, Select (finite p d) (members p raw)
      (hull u.series (Env.slots (finite p d) m) (le_of_lt (affordable hi hc)) (Pos e c))
      v.col H a n v.arg y := by
  have du : Definable (Pos e c) := dpPos (dt_const e) (dt_const c) (dt_var 0)
  have b := Relative.fromColumn (c := u) (Env.liftFinite (finite p d) m)
    (t.rep hi hc) du (le_of_lt (affordable hi hc)) v
  exact separate w z loc v.front o v.valid b hi mark
    (le_trans (depthLow c) (succ_le_of_lt hc)) start endAt n

#print axioms separate
#print axioms tapeSelect
end LTF.TOP3.Command.Heredity
