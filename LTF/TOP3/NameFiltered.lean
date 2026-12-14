import LTF.TOP3.NameFilter

/-! The code for the filtered set is chosen before any future
column, row, or query. Formulas range over the internal tape. The
new code belongs to the relative layer over the original domain. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d X a b i j k q r x y n v c : M}
  {T : Table s t} {p : lt (num 0) h} {L : Series T h H l}
  {F G : M → M} {A : Prefix (domain T p d) r}

def CheckedFilter (w : World L p d) (hd : lt d H) (a n v c y : M) :=
  (Relative.slots (finite T p)).ok (S (w.col H)) y ∧
  ∀ (j : M) (z : World L p d), Row T h j → Edge T h H (image T j w.col) z.col →
    let t := (Relative.slots (finite T p)).push j y
    (Relative.slots (finite T p)).ok (z.col (num 0)) t ∧
    ∀ x, Env.Off d (cap T p) n ((domain T p d).push j w.arg) z.arg → Load z n x →
      (Relative.mem (finite T p) t x →
        H6.Names.mem x ((slots T p).push j a) ∧ (signs L p v hd c).pos z) ∧
      (H6.Names.mem x ((slots T p).push j a) → (signs L p v hd c).pos z →
        ¬ Relative.Refused (finite T p) z.col t x)

theorem checkFilter (w : World L p d) (o : Ok s (w.col (num 0)) a)
    (hd : lt d H) (md : le (num 2) d) (hr : le r d)
    (vs : (signs L p v hd c).pos = A.test L (le_trans hr (le_of_lt hd)))
    (ff : Relative.Family (slots T p) (w.col H) (filtered A w.col H a n w.arg))
    (u : Relative.Code s (cap T p) (w.col H) y (filtered A w.col H a n w.arg)) :
    CheckedFilter w hd a n v c y := by
  refine ⟨⟨succ_le_of_lt w.front.top,_,_,le_trans w.front.start
    (w.front.mono (zero_le _) (le_refl _)),lt_succ_self _,ff,u⟩,?_⟩
  intro j z row edge t
  refine ⟨ff.live (finite T p) u w.front row edge,?_⟩
  intro x off read
  rw [vs]
  constructor
  · intro m
    exact filterRead w z edge (le_trans hr (le_of_lt hd)) off read
      ((ff.observed (finite T p) u row edge.src.top).mp m)
  · intro hit yes
    obtain ⟨q,k,b⟩ := Relative.returning row edge hd
    have hyes : A.holds z.arg z.col := yes
    obtain ⟨fix,good⟩ := filterReturn w z o b (le_of_lt hd) hr off read hit hyes
    exact b.replies ff u (le_of_lt hd) md fix good

theorem filterInternal {u : Chain T h H l X} (w : World u.series p d)
    (o : Ok s (w.col (num 0)) a) (n : M) (g : written u.series p v d)
    (hd : lt d H) (md : le (num 2) d) (c : M) (hc : lt c d) :
    ∃ y, CheckedFilter w hd a n v c y := by
  have du : Definable (Pos v c) := dpPos (dt_const v) (dt_const c) (dt_var 0)
  have e := Relative.fromColumn (c := u) (Env.liftFinite (finite T p) d)
    (g.rep hd hc) du (le_of_lt (affordable hd hc)) w
  have ff := filterFamily w o e n
  obtain ⟨y,m⟩ := ff.code (finite T p)
  exact ⟨y,checkFilter w o hd md (le_trans (depthLow c) (succ_le_of_lt hc))
    (testPos _ _ _ hd hc) ff m⟩

#print axioms filterInternal
end LTF.TOP3.Command.Names
