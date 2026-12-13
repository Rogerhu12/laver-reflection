import LTF.I.InternalCell
import LTF.A.Interpret

/-! Definable collection for arbitrary coded matrices through the endpoint. -/
namespace LTF.I.Translate.Source
open A.Model A.Model.Cutoff
variable {M : Type} [Ops M] [IsPA M] {a c v x y : M}

theorem truthDef (y a : M) : Definable (fun i => Holds y (pair i a)) := by
  let p : A.Fm 2 := A.truthBdG (.var 0) (.var 1)
  let e := fun ρ : Fin 1 → M => ext y (ext (pair (ρ 0) a) Fin.elim0)
  have eq : (fun ρ : Fin 1 → M => Holds y (pair (ρ 0) a)) =
      (fun ρ => sat (e ρ) p.out) := by
    funext ρ
    unfold p
    rw [sat_truthBdG]
    rfl
  unfold Definable
  rw [eq]
  apply dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_const y
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact dt_pair (dt_var 0) (dt_const a)

theorem forceDef (y a : M) :
    Definable₂ (fun i => Force y (pair i a) (Holds y (pair i a))) := by
  have ev := truthDef y a
  unfold Definable₂ Force Value
  repeat' first
    | apply dp_closed
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dp_lt
    | apply dp_and
    | apply dp_iff
    | apply dp_imp
    | apply dp_all
    | (apply app₁ ev; apply dt_var)
theorem quantify {P : Prop} (l : Evaluates x a v)
    (ih : ∀ i, Cell y (pair i a) (Holds y (pair i a)))
    (st : ∀ B s u, TB B x a v → Binder B s u a x y →
      (∀ i, lt i (S v) → lt (pair i a) B ∧ mark s y (pair i a)) →
      (∀ i, lt i v → (mark u y (pair i a) ↔ Holds y (pair i a))) →
      Rule B s u c a P) :
    Large (Force c a P) := by
  obtain ⟨L,hL⟩ := l
  have d := collect (S v) _ (forceDef y a) (fun i => (ih i).1)
  apply (((Large.bound c).both (Large.bound a)).both ((Large.bound L).both d)).map
  rintro B ⟨⟨hc,ha⟩,hl,h⟩
  have ht := tb_mono hL (le_of_lt hl)
  refine ⟨hc,ha,fun s u cl => ?_⟩
  have hp := (h (num 0) (zero_lt_succ _)).1
  apply st B s u ht ((cl _ ha).2 _ ht.1 _ hp).2.2 _ _ hc
  · exact fun i hi => ⟨(h i hi).2.1, ((h i hi).2.2 s u cl).1⟩
  · exact fun i hi => ((h i (lt_trans hi (lt_succ_self _))).2.2 s u cl).2

theorem allCell (l : Evaluates x a v) (ih : ∀ i, Cell y (pair i a) (Holds y (pair i a))) :
    Cell (node 11 x y) a (∀ i, lt i v → Holds y (pair i a)) := by
  constructor
  · apply quantify l ih
    intro B s u ht cl marks ev hc
    obtain ⟨m,g⟩ := (cl _ ht marks).1 hc
    exact ⟨m,g.trans ⟨fun f i hi => (ev i hi).mp (f i hi),fun f i hi => (ev i hi).mpr (f i hi)⟩⟩
  · intro B s u t hc ha h
    obtain ⟨z,hz,q,_⟩ := entry_all.mp ((t _ _ hc hc ha).1.mp h)
    obtain ⟨_,hv⟩ := l
    rw [← tb_unique_cross hz hv]
    apply ((t.binder ha z hz q).1 hc).2.trans
    apply forall_congr'
    intro i
    apply imp_congr_ctx Iff.rfl
    intro hi
    obtain ⟨hb,hm⟩ := q i (lt_succ.mpr (.inl hi))
    exact (ih i).2 B s u t (lt_trans (node_right ..) hc) hb hm

theorem exCell (l : Evaluates x a v) (ih : ∀ i, Cell y (pair i a) (Holds y (pair i a))) :
    Cell (node 12 x y) a (∃ i, lt i v ∧ Holds y (pair i a)) := by
  constructor
  · apply quantify l ih
    intro B s u ht cl marks ev hc
    obtain ⟨m,g⟩ := (cl _ ht marks).2 hc
    exact ⟨m,g.trans ⟨fun ⟨i,hi,f⟩ => ⟨i,hi,(ev i hi).mp f⟩,
      fun ⟨i,hi,f⟩ => ⟨i,hi,(ev i hi).mpr f⟩⟩⟩
  · intro B s u t hc ha h
    obtain ⟨z,hz,q,_⟩ := entry_ex.mp ((t _ _ hc hc ha).1.mp h)
    obtain ⟨_,hv⟩ := l
    rw [← tb_unique_cross hz hv]
    apply ((t.binder ha z hz q).2 hc).2.trans
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    obtain ⟨hb,hm⟩ := q i (lt_succ.mpr (.inl hi))
    exact (ih i).2 B s u t (lt_trans (node_right ..) hc) hb hm

end LTF.I.Translate.Source
