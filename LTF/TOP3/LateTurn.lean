import LTF.TOP3.OrbitPoints

/-! Cutting a chain by one coordinate leaves room for a second
copy on the same table. The witness for the two endpoints agrees
on the short prefix and its guard bounds the whole copy. -/
namespace LTF.TOP3.Command.Late
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l K r i j : M}
    {T : Table s t} {C D F G : M → M}

theorem cut (e : Edge T h H C D) (k : le K H) : Edge T h K C D :=
  ⟨e.src.cut k,e.dst.cut k,e.before k (zero_le _),
    fun i hi => e.atPos i (lt_of_lt_of_le hi k)⟩

theorem changeLeft (e : Edge T h K C D) (f : Front s h K F)
    (a : ∀ i, le i K → C i = F i) : Edge T h K F D := by
  refine ⟨f,e.dst,by rw [← a K (le_refl _)]; exact e.sep,?_⟩
  intro r hr
  obtain ⟨q,w⟩ := e.atPos r hr
  refine ⟨q,?_,?_,w.guard⟩
  · rw [← a _ (zero_le _)]
    exact w.row
  intro i hi
  rw [← a _ (le_trans hi (le_of_lt hr))]
  exact w.agree i hi

theorem changeRight (e : Edge T h K C D) (f : Front s h K F)
    (a : ∀ i, le i K → D i = F i) : Edge T h K C F := by
  refine ⟨e.src,f,by rw [← a _ (zero_le _)]; exact e.sep,?_⟩
  intro r hr
  obtain ⟨q,w⟩ := e.atPos r hr
  refine ⟨q,w.row,?_,?_⟩
  · intro i hi
    rw [← a _ (le_trans hi (le_of_lt hr))]
    exact w.agree i hi
  rw [← a _ (le_of_lt hr),← a _ (succ_le_of_lt hr)]
  exact w.guard

theorem turn (e : Edge T h (S r) C D) :
    ∃ q, Row T h q ∧ Edge T h r D (image T q D) ∧
      Edge T h r C (image T q D) ∧ le (image T q D r) (D (S r)) := by
  obtain ⟨q,w⟩ := e.atPos r (lt_succ_self r)
  have row : Row T h q :=
    ⟨w.row.small,fun i l => w.row.fix i (lt_of_lt_of_le l e.src.start)⟩
  have base := cut e (le_of_lt (lt_succ_self r))
  have right : Edge T h r D (image T q D) :=
    changeLeft (base.map (j := q) (lt_of_le_of_lt w.guard e.dst.top)) base.dst w.agree
  exact ⟨q,row,right,base.trans right,w.guard⟩

/-- Two successive intervals of the original length. Their
common endpoint agrees through the shortened height. -/
theorem doubled (L : Series T h (S r) l) (pos : lt (num 0) l) :
    ∃ q, Row T h q ∧ (∀ i, le i r →
      image T q (L.col (num 0)) i = L.col l i) ∧
      le (image T q (L.col l) r) (L.col l (S r)) ∧
      ∀ a b, lt a b → le b l →
        Edge T h r (L.col a) (L.col b) ∧
        Edge T h r (image T q (L.col a)) (image T q (L.col b)) := by
  have e := L.edge _ _ pos (le_refl l)
  obtain ⟨q,w⟩ := e.atPos r (lt_succ_self r)
  have row : Row T h q :=
    ⟨w.row.small,fun i h => w.row.fix _ (lt_of_lt_of_le h e.src.start)⟩
  refine ⟨q,row,w.agree,w.guard,?_⟩
  intro a b k d
  have small : lt (T.action q (L.col b r)) s := by
    have f : le (L.col b r) (L.col l r) := by
      rcases d with z|rfl
      · exact le_of_lt ((L.edge _ _ z (le_refl _)).before
          (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _)))
      exact le_refl _
    exact lt_of_le_of_lt (T.act_mono f) (lt_of_le_of_lt w.guard e.dst.top)
  have left := cut (L.edge a b k d) (le_of_lt (lt_succ_self r))
  exact ⟨left,left.map small⟩

#print axioms turn
#print axioms doubled
end LTF.TOP3.Command.Late
