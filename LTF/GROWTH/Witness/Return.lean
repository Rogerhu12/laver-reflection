import LTF.GROWTH.Witness.Pigeon

/-! A possible observation pulls back along an action even when
only coordinate zero agrees. The guard in coordinate two is needed
to leave room for a further move of the trial. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.TOP3.Command.Heredity.Expiry (Tri expressed)
variable {M Y : Type} [Ops M] [IsPA M] {s t h H l r x i k q n b u a : M} {T : Table s t}
  {L : Series T h H l} {P : Slots T h M} {F : Slots T h Y} {C D Z : M → M} {O : Tri M}
variable {j : M}

theorem lowHigh (f : Front s h r C) (hi : lt (num 2) r) :
    le (C (num 0)) (C (num 2)) := f.mono (zero_le _) (le_of_lt hi)

theorem allowed.pull (ok : P.ok u a) (lo : le u (C (num 2)))
    (r : Row T h q) (same : T.action q (C (num 0)) = D (num 0))
    (lim : le (T.action q (C (num 2))) (D (num 2)))
    (z : allowed P O (P.push q a) D n) :
    allowed P O a C n := by
  obtain ⟨i,w,t,m⟩ := z
  obtain ⟨k,e⟩ := compose T i q
  have b : lt (T.action k (C (num 2))) s := by
    rw [e.action]
    exact lt_of_le_of_lt (T.act_mono lim) t
  have sm := lt_of_le_of_lt (T.act_mono lo) b
  refine ⟨k,e.row w r,b,?_⟩
  rw [e.action,same,← P.mul ok w r e sm]
  exact m

theorem allowed.shrink (z : allowed P O a D n)
    (same : C (num 0) = D (num 0)) (lim : le (C (num 2)) (D (num 2))) :
    allowed P O a C n := by
  obtain ⟨i,w,t,m⟩ := z
  exact ⟨i,w,lt_of_le_of_lt (T.act_mono lim) t,by rw [same]; exact m⟩

theorem allowed.previous (e : Edge T (num 0) r C D) (hi : lt (num 2) r)
    (ok : P.ok u a) (base : le h u) (lo : le u (C (num 0)))
    (same : D (num 0) = Z (num 0)) (lim : le (D (num 1)) (Z (num 2)))
    (m : allowed P O a Z n) :
    allowed P O a C n := by
  obtain ⟨i,w⟩ := e.atPos (num 0) (lt_trans (num_lt.mpr (by decide : 0 < 2)) hi)
  have fix : Row T u i := ⟨w.row.small,fun k v => w.row.fix _ (lt_of_lt_of_le v lo)⟩
  have row : Row T h i := ⟨w.row.small,fun k v => fix.fix k (lt_of_lt_of_le v base)⟩
  refine allowed.pull ok (le_trans lo (lowHigh e.src hi)) row
    ((w.agree _ (le_refl _)).trans same) ?_ ?_
  · exact le_trans (T.act_mono (le_of_lt (e.before (le_of_lt hi) (zero_le _))))
      (le_trans w.guard (by rw [← numeral 0]; exact lim))
  · rw [P.fixed ok fix]
    exact m

theorem allowed.along (e : Edge T h H C D) (hi : lt (num 2) H)
    (ok : P.ok (C (num 0)) a) (z : allowed P O a D n) :
    allowed P O a C n := by
  refine allowed.previous (shorten e (le_refl _) (fun _ _ => rfl) (fun _ _ => rfl))
    hi ok e.src.start (le_refl _) rfl ?_ z
  exact e.dst.mono (le_of_lt (num_lt.mpr (by decide : 1 < 2))) (le_of_lt hi)

def Chosen (P : Slots T h M) (O : Tri M) (x a : M) (C : M → M) :=
  (∀ n, le n x → ¬ allowed P O a C n) ∨
  ∃ n, le n x ∧ O (C (num 0)) n a ∧ ∀ m, lt m n → ¬ allowed P O a C m

theorem pickNone (e : Edge T (num 0) r C D) (hi : lt (num 2) r)
    (ok : P.ok (C (num 0)) a) (base : le h (C (num 0)))
    (gap : lt u (D (num 0)))
    (no : ∀ n, le n x → ¬ allowed P O a D n) :
    ∃ j, Row T h j ∧ lt (T.action j u) s ∧ Chosen P O x (P.push j a) (image T j C) := by
  obtain ⟨j,w⟩ := e.atPos (num 2) hi
  refine ⟨j,⟨w.row.small,fun k v => w.row.fix _ (lt_of_lt_of_le v base)⟩,?_,?_⟩
  · exact lt_of_le_of_lt (T.act_mono (le_trans (le_of_lt gap) (lowHigh e.dst hi)))
      (lt_of_le_of_lt w.guard (e.dst.bound (succ_le_of_lt hi)))
  rw [P.fixed ok w.row]
  left
  intro n z m
  exact no _ z (m.shrink (w.agree _ (zero_le _)).symm (.inr (w.agree _ (le_refl _)).symm))

theorem pickSome (e : Edge T (num 0) r C Z) (g : Edge T (num 0) r D Z)
    (hi : lt (num 2) r) (ok : P.ok (C (num 0)) a) (base : le h (C (num 0)))
    (old : le (C (num 0)) (D (num 0))) (gap : lt u (Z (num 0)))
    (b : le n x) (y : allowed P O a Z n)
    (no : ∀ m, lt m n → ¬ allowed P O a D m) :
    ∃ j, Row T h j ∧ lt (T.action j u) s ∧ Chosen P O x (P.push j a) (image T j C) := by
  obtain ⟨i,w⟩ := e.atPos (num 1) (lt_trans (num_lt.mpr (by decide : 1 < 2)) hi)
  have ri : Row T h i := ⟨w.row.small,fun k v => w.row.fix _ (lt_of_lt_of_le v base)⟩
  obtain ⟨q,rq,live,yes⟩ := y
  obtain ⟨j,k⟩ := compose T q i
  have first := w.agree _ (zero_le _)
  have second := w.agree _ (le_refl _)
  have limit : lt (T.action j (C (num 0))) s := by
    rw [k.action,first]
    exact lt_of_le_of_lt (T.act_mono (lowHigh e.dst hi)) live
  refine ⟨j,k.row rq ri,?_,?_⟩
  · rw [k.action]
    have low := e.dst.mono (zero_le _) (le_of_lt
      (lt_trans (num_lt.mpr (by decide : 1 < 2)) hi))
    have guard := w.guard
    rw [← numeral 1] at guard
    exact lt_of_le_of_lt (T.act_mono (le_trans
      (T.act_mono (le_trans (le_of_lt gap) low)) guard)) live
  rw [k.image_eq,← P.mul ok rq ri k limit,P.fixed ok w.row]
  right
  refine ⟨n,b,?_,?_⟩
  · unfold image
    rw [first]
    exact yes
  intro m hm bad
  have limit' : lt (T.action i (C (num 0))) s := by
    rw [first]
    exact e.dst.bound (zero_le _)
  have moved := P.valid ok ri limit'
  rw [P.fixed ok w.row] at moved
  have earlier := allowed.pull (C := image T i C) moved (T.act_mono (lowHigh e.src hi))
    rq rfl (le_refl _) bad
  refine no m hm (allowed.previous g hi ok base old first.symm ?_ earlier)
  rw [← second]
  exact T.act_mono (e.src.mono (le_of_lt (num_lt.mpr (by decide : 1 < 2))) (le_of_lt hi))

#print axioms pickSome
end LTF.GROWTH.Witness
