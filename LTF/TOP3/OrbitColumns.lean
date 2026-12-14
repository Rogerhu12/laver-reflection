import LTF.TOP3.OrbitRows

/-! The column heights, rows, and time indices here all live in the PA
model. A witness at one height need not agree with the witness at another. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H r j : M} {T : Table s t}
variable {C D Z : M → M}

structure Front (s h r : M) (C : M → M) : Prop where
  top : lt (C r) s
  inc : ∀ {i k}, lt i k → le k r → lt (C i) (C k)
  start : le h (C (num 0))

theorem Front.mono (f : Front s h r C) {i k : M} (b : le i k) (a : le k r) :
    le (C i) (C k) := by
  rcases b with b|rfl
  · exact le_of_lt (f.inc b a)
  · exact le_refl _

theorem Front.bound (f : Front s h r C) {i : M} (hi : le i r) : lt (C i) s :=
  lt_of_le_of_lt (f.mono hi (le_refl _)) f.top

theorem Front.cut (f : Front s h H C) (hr : le r H) : Front s h r C :=
  ⟨f.bound hr,fun i a => f.inc i (le_trans a hr),f.start⟩

theorem Front.base (f : Front s h r C) : le h s :=
  le_trans f.start (le_of_lt (f.bound (zero_le _)))

noncomputable def image (T : Table s t) (j : M) (C : M → M) : M → M :=
  fun i => T.action j (C i)

theorem Compose.image_eq {p q : M} (g : Compose T p q j) (C : M → M) :
    image T j C = image T p (image T q C) := funext fun i => g.action _

theorem Front.map (f : Front s h r C) (small : lt (T.action j (C r)) s) :
    Front s h r (image T j C) := by
  refine ⟨small,?_,le_trans f.start (T.act_ge (le_of_lt (f.bound (zero_le _))) _)⟩
  intro i k hi hk
  exact T.act_strict (lt_of_le_of_lt
    (T.act_mono (f.mono (le_trans (le_of_lt hi) hk) (le_refl _))) small) (f.inc hi hk)

structure Witness (T : Table s t) (r : M) (C D : M → M) (q : M) : Prop where
  row : Row T (C (num 0)) q
  agree : ∀ i, le i r → T.action q (C i) = D i
  guard : le (T.action q (D r)) (D (S r))

structure Edge (T : Table s t) (h H : M) (C D : M → M) : Prop where
  src : Front s h H C
  dst : Front s h H D
  sep : lt (C H) (D (num 0))
  atPos : ∀ r, lt r H → ∃ q, Witness T r C D q

namespace Edge

theorem before (e : Edge T h H C D) {i k : M} (b : le i H) (a : le k H) :
    lt (C i) (D k) :=
  lt_of_le_of_lt (e.src.mono b (le_refl _))
    (lt_of_lt_of_le e.sep (e.dst.mono (zero_le _) a))

theorem map (e : Edge T h H C D) (d : lt (T.action j (D H)) s) :
    Edge T h H (image T j C) (image T j D) := by
  have c : lt (T.action j (C H)) s :=
    lt_of_le_of_lt (T.act_mono (le_of_lt (e.before (le_refl _) (le_refl _)))) d
  refine ⟨e.src.map c,e.dst.map d,T.act_strict c e.sep,?_⟩
  intro i hi
  obtain ⟨q,w⟩ := e.atPos i hi
  refine ⟨T.star j q,⟨T.star_lt ..,
    T.fix_lift (le_of_lt (e.src.bound (zero_le _))) w.row.fix j⟩,?_,?_⟩
  · intro k hk
    unfold image
    rw [T.act_intertwine,w.agree k hk]
  · unfold image
    rw [T.act_intertwine]
    exact T.act_mono w.guard

theorem trans (e : Edge T h H C D) (f : Edge T h H D Z) : Edge T h H C Z := by
  refine ⟨e.src,f.dst,lt_trans e.sep (f.before (zero_le _) (zero_le _)),?_⟩
  intro i hi
  obtain ⟨q,w⟩ := e.atPos i hi
  obtain ⟨p,u⟩ := f.atPos i hi
  have fix (k : M) (hk : le k H) : T.action p (C k) = C k :=
    u.row.fix _ (e.before hk (zero_le _))
  have g := T.fix_lift (le_of_lt (e.src.bound (zero_le _))) w.row.fix p
  rw [fix _ (zero_le _)] at g
  refine ⟨T.star p q,⟨T.star_lt ..,g⟩,?_,?_⟩
  · intro k hk
    have a := T.act_intertwine p q (C k)
    rw [fix k (le_trans hk (le_of_lt hi)),w.agree k hk,u.agree k hk] at a
    exact a
  · have gap := f.before (succ_le_of_lt hi) (le_of_lt hi)
    have bound : lt (T.action p (D (S i))) s :=
      lt_of_le_of_lt (le_trans (T.act_mono (le_of_lt gap)) u.guard)
        (f.dst.bound (succ_le_of_lt hi))
    have l := T.act_intertwine p q (D i)
    rw [u.agree i (le_refl _)] at l
    rw [l]
    exact le_trans (T.act_mono w.guard)
      (le_trans (le_of_lt (T.act_strict bound gap)) u.guard)

end Edge
#print axioms Edge.trans
end LTF.TOP3.Command
