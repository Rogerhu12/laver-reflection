import LTF.I.ReferenceHorn
import LTF.A.AssignmentAccess

/-! Functionality of the graph compiler in arbitrary models.  For primitive
recursion a separating table needs one transition past the requested time.
Build a partial deterministic table by internal induction.  Neither totality
of the step nor an external enumeration of its nonstandard inputs is used. -/
namespace LTF.I.References
open LTF.A.Model LTF.B LTF.B.HeadCheck

variable {M : Type} [Ops M]

theorem runsDef (a : Raw.A) : Definable₂ (Runs (M := M) a) := by
  refine ⟨[],fun ρ _ => ⟨a.graph (.var (slot (0 : Fin 2))) (.var (slot (1 : Fin 2))),fun e => ?_⟩⟩
  rw [satGraph,val,val,join_slot,join_slot]

private def Det (M : Type) [Ops M] (a : Raw.A) :=
  ∀ x y z : M, Runs a x y → Runs a x z → y = z

private def PrefixTable (f : Raw.A) (x d k : M) :=
  ∃ s, mark s (num 0) d ∧
    (∀ i z w, mark s i z → mark s i w → z = w) ∧
    (∀ i z, mark s i z → le i k) ∧
    ∀ i, lt i k → ∀ z w, mark s i z → Runs f (pair x (pair i z)) w → mark s (S i) w

private theorem tableDef (f : Raw.A) (x d : M) : Definable (PrefixTable f x d) := by
  have hr := runsDef (M := M) f
  have hb : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold PrefixTable mark le pair S
  definable

variable [IsPA M]

private theorem seedTable (f : Raw.A) (x d : M) : PrefixTable f x d (num 0) := by
  let j := pair (num 0) d
  have dp : Definable (fun t => t = j) := dp_eq (dt_var 0) (dt_const j)
  obtain ⟨s,put,get⟩ := table dp (S j)
  have read (i y : M) (h : mark s i y) : i = num 0 ∧ y = d := pair_inj (get _ h)
  exact ⟨s,put j (lt_succ_self _) rfl,
    fun i z w hz hw => (read i z hz).2.trans (read i w hw).2.symm,
    fun i z hz => .inr (read i z hz).1,fun i hi => (not_lt_zero i hi).elim⟩

private theorem addPoint (s k v : M) :
    ∃ t, ∀ i z, mark t i z ↔ mark s i z ∨ (i = k ∧ z = v) := by
  let j := pair k v
  have hd : Definable (fun a => bit s a ∨ a = j) := by
    unfold bit pair S
    definable
  obtain ⟨t,put,get⟩ := table hd (add s (S j))
  refine ⟨t,fun i z => ⟨fun h => (get _ h).imp_right pair_inj,?_⟩⟩
  rintro (h|⟨rfl,rfl⟩)
  · apply put _ _ (.inl h)
    obtain ⟨q,_,r,_,e⟩ := h
    refine lt_of_lt_of_le ?_ (le_add_right s _)
    rw [e]
    exact lt_of_lt_of_le (fst_lt_pair _ q) (le_add_right _ r)
  · exact put j (lt_of_lt_of_le (lt_succ_self _) (le_add_left s _)) (.inr rfl)

private theorem stepTable {f : Raw.A} {x d k : M} (hf : Det M f)
    (h : PrefixTable f x d k) : PrefixTable f x d (S k) := by
  obtain ⟨s,seed,uniq,bound,step⟩ := h
  have old (i z : M) (hz : mark s i z) : lt i (S k) := lt_succ.mpr (bound i z hz)
  by_cases next : ∃ z w, mark s k z ∧ Runs f (pair x (pair k z)) w
  · obtain ⟨u,v,hu,hv⟩ := next
    obtain ⟨t,mem⟩ := addPoint s (S k) v
    refine ⟨t,(mem ..).mpr (.inl seed),?_,?_,?_⟩
    · intro i z w hz hw
      rcases (mem ..).mp hz with a|⟨rfl,rfl⟩
      · rcases (mem ..).mp hw with b|⟨rfl,_⟩
        · exact uniq i z w a b
        · exact (lt_irrefl _ (old _ _ a)).elim
      · rcases (mem ..).mp hw with b|⟨_,e⟩
        · exact (lt_irrefl _ (old _ _ b)).elim
        · exact e.symm
    · intro i z hz
      exact ((mem ..).mp hz).elim (fun a => .inl (old _ _ a)) (fun b => .inr b.1)
    · intro i hi z w hz hw
      have a := ((mem ..).mp hz).resolve_right (fun e => (lt_irrefl (S k)) (e.1 ▸ hi))
      apply (mem ..).mpr
      rcases lt_succ.mp hi with l|rfl
      · exact .inl (step i l z w a hw)
      · rw [uniq _ _ _ a hu] at hw
        exact .inr ⟨rfl,hf _ _ _ hw hv⟩
  · refine ⟨s,seed,uniq,fun i z hz => .inl (old _ _ hz),?_⟩
    intro i hi z w hz hw
    rcases lt_succ.mp hi with l|rfl
    · exact step i l z w hz hw
    · exact (next ⟨z,w,hz,hw⟩).elim

private theorem detPrim {a b f : Raw.A} (ha : Det M a) (hb : Det M b) (hf : Det M f) :
    Det M (.prim a b f) := by
  intro x y z hy hz
  obtain ⟨d,hd,k,hk,ry⟩ := runPrim hy
  obtain ⟨e,he,j,hj,rz⟩ := runPrim hz
  rw [ha _ _ _ he hd,hb _ _ _ hj hk] at rz
  obtain ⟨s,h0,uniq,_,step⟩ := induction_on (S k) (tableDef f x d)
    (seedTable _ _ _) (fun _ => stepTable hf)
  have step' (i : M) (hi : ∃ t, k = add i t) : lt i (S k) := by
    obtain ⟨t,e⟩ := hi
    rw [e]
    exact lt_succ.mpr (le_add_right _ _)
  exact uniq k y z (ry s ⟨h0,fun i hi => step i (step' i hi)⟩)
    (rz s ⟨h0,fun i hi => step i (step' i hi)⟩)

private theorem minusUnique {a b y : M} (e : add y b = a) (h : le a b) : y = num 0 := by
  rcases zero_or_succ y with h0|⟨t,rfl⟩
  · exact h0
  · rw [← e] at h
    exact (not_lt_of_le h (lt_add_of_pos_left (zero_lt_succ t) b)).elim

omit [IsPA M] in
private theorem readLe {n : Nat} (ρ : Fin n → M) (u v : Laver.Arith.Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

theorem readMinus {a b : Raw.A} {x y : M} (h : Runs (.sub a b) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧ (add y v = u ∨ y = num 0 ∧ le u v) := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, Raw.minus, readLe, sat_ex, sat_and, satGraph, sat,
    satUnion, val_lift, val] at h
  obtain ⟨u,hu,v,hv,r⟩ := h
  refine ⟨u,v,hu,hv,r.imp_right ?_⟩
  rintro ⟨e,t,ht⟩
  refine ⟨e,?_⟩
  change v = add u t at ht
  rw [ht]
  exact le_add_right _ _

omit [IsPA M] in
theorem readAdd {a b : Raw.A} {x y : M} (h : Runs (.add a b) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧ y = add u v := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat, val_lift, val] at h
  obtain ⟨u,hu,v,hv,r⟩ := h
  exact ⟨u,v,hu,hv,r⟩

private theorem deterministic (a : Raw.A) : Det M a := by
  induction a with
  | id => exact fun _ _ _ h g => (runId h).trans (runId g).symm
  | lit _ => exact fun _ _ _ h g => (runLit h).trans (runLit g).symm
  | hd a ih =>
    intro x y z hy hz
    obtain ⟨u,hu,⟨h,e⟩|⟨v,h⟩⟩ := runHd hy
    · obtain ⟨w,hw,⟨_,g⟩|⟨t,g⟩⟩ := runHd hz
      · exact e.trans g.symm
      · exact (nonzero z t (g.symm.trans ((ih _ _ _ hw hu).trans h))).elim
    · exact (hdOf (fun _ hw => (ih _ _ _ hw hu).trans h) hz).symm
  | tl a ih =>
    intro x y z hy hz
    obtain ⟨u,hu,⟨h,e⟩|⟨v,h⟩⟩ := runTl hy
    · obtain ⟨w,hw,⟨_,g⟩|⟨t,g⟩⟩ := runTl hz
      · exact e.trans g.symm
      · exact (nonzero t z (g.symm.trans ((ih _ _ _ hw hu).trans h))).elim
    · exact (tlOf (fun _ hw => (ih _ _ _ hw hu).trans h) hz).symm
  | comp f g hf hg =>
    intro x y z hy hz
    obtain ⟨u,hu,ey⟩ := runComp hy
    obtain ⟨v,hv,ez⟩ := runComp hz
    rw [hg _ _ _ hu hv] at ey
    exact hf _ _ _ ey ez
  | pair a b ha hb =>
    intro x y z hy hz
    obtain ⟨u,v,hu,hv,ey⟩ := runPair hy
    obtain ⟨r,s,hr,hs,ez⟩ := runPair hz
    rw [ey,ez,ha _ _ _ hu hr,hb _ _ _ hv hs]
  | add a b ha hb =>
    intro x y z hy hz
    obtain ⟨u,v,hu,hv,ey⟩ := readAdd hy
    obtain ⟨r,s,hr,hs,ez⟩ := readAdd hz
    rw [ey,ez,ha _ _ _ hu hr,hb _ _ _ hv hs]
  | sub a b ha hb =>
    intro x y z hy hz
    obtain ⟨u,v,hu,hv,ey⟩ := readMinus hy
    obtain ⟨r,s,hr,hs,ez⟩ := readMinus hz
    rw [ha _ _ _ hu hr,hb _ _ _ hv hs] at ey
    rcases ey with e|⟨e,h⟩ <;> rcases ez with g|⟨g,k⟩
    · exact add_right_cancel (e.trans g.symm)
    · exact (minusUnique e k).trans g.symm
    · exact e.trans (minusUnique g h).symm
    · exact e.trans g.symm
  | ite a b c f ha hb hc hf =>
    intro x y z hy hz
    obtain ⟨u,v,hu,hv,ey⟩ := runIf hy
    obtain ⟨r,s,hr,hs,ez⟩ := runIf hz
    rw [ha _ _ _ hu hr,hb _ _ _ hv hs] at ey
    rcases ey with ⟨e,h⟩|⟨e,h⟩ <;> rcases ez with ⟨g,k⟩|⟨g,k⟩
    · exact hc _ _ _ h k
    · exact (g e).elim
    · exact (e g).elim
    · exact hf _ _ _ h k
  | prim _ _ _ ha hb hf => exact detPrim ha hb hf

theorem runsUnique {a : Raw.A} {x y z : M} (h : Runs a x y) (g : Runs a x z) : y = z :=
  deterministic a _ _ _ h g

theorem wfNonzero {a : M} (h : Runs Raw.wf a (num 1)) : a ≠ num 0 := by
  intro e
  rw [e] at h
  have h0 : Runs Raw.wf (num 0 : M) (num 0) :=
    (satGraph Fin.elim0 Raw.wf (.num 0) (.num 0)).mp
      (sound (Raw.wf.ground (x := 0) (y := 0) (by simp [Raw.wf,Raw.foldN_zero])) _)
  exact oneNe (runsUnique h h0)

end LTF.I.References
