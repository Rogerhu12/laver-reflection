import LTF.TOP3.HereditaryLayer

/-! The grades count added layers. Grade zero is the original
domain and uses its original membership relation. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

structure Grades (P : Slots T h M) (raw : M → M → M → Prop) (r : M → M) (m : M) : Prop where
  graph : Definable₂ (fun x z => r x = z)
  bound : ∀ {u x}, P.ok u x → le (r x) m
  stable : ∀ {u x j}, P.ok u x → Row T h j → lt (T.action j u) s →
    r (P.push j x) = r x
  down : ∀ {u x y}, P.ok u y → raw u x y → lt (num 0) (r y) → lt (r x) (r y)
  base : ∀ {u x y}, P.ok u y → raw u x y → r y = num 0 → r x = num 0

theorem zero (P : Slots T h M) (raw : M → M → M → Prop) :
    Grades P raw (fun _ => num 0) (num 0) :=
  ⟨dp_eq (dt_const _) (dt_var 1),fun _ => le_refl _,fun _ _ _ => rfl,
    fun _ _ h => (lt_irrefl _ h).elim,fun _ _ _ => rfl⟩

noncomputable def grade (b m : M) (r : M → M) (x : M) :=
  open Classical in if lt x b then r x else S m

variable {rank : M → M}

theorem gradeLow (l : lt x b) : grade b m rank x = rank x := by
  rw [grade,if_pos l]

theorem gradeTop (b m x : M) (r : M → M) : grade b m r (add b x) = S m := by
  rw [grade,if_neg (not_lt_of_le (le_add_right b x))]

theorem gradeDef (a : Grades P raw rank m) (b : M) :
    Definable₂ (fun x z => grade b m rank x = z) := by
  have eq (x z : M) : grade b m rank x = z ↔
      lt x b ∧ rank x = z ∨ ¬ lt x b ∧ S m = z := by
    by_cases f : lt x b <;> simp [grade,f]
  unfold Definable₂
  simp only [eq]
  exact dp_or (dp_and (dp_lt (dt_var 0) (dt_const b))
    (app₂ (R := fun x z => rank x = z) a.graph (dt_var 0) (dt_var 1)))
    (dp_and (dp_not (dp_lt (dt_var 0) (dt_const b))) (dp_eq (dt_const _) (dt_var 1)))

theorem grades (p : Env.Finite P b) (f : Rows P raw) (a : Grades P raw rank m) (d : M) :
    Grades (layer p d) (members p raw) (grade b m rank) (S m) where
  graph := gradeDef a b
  bound := by
    rintro u x (g|⟨_,_,z,rfl,_⟩)
    · rw [gradeLow (p.small g)]
      exact le_trans (a.bound g) (le_of_lt (lt_succ_self _))
    rw [gradeTop]
    exact le_refl _
  stable := by
    rintro u x j (g|⟨_,_,z,rfl,_⟩) w l
    · change grade b m rank (push p j x) = _
      rw [pushOld p (p.small g),gradeLow (p.small (P.valid g w l)),
        gradeLow (p.small g),a.stable g w l]
    change grade b m rank (push p j (add b z)) = _
    rw [pushNew,gradeTop,gradeTop]
  down := by
    intro u x y g t
    have ok := memberOld p f g t
    rw [gradeLow (p.small ok)]
    rcases g with o|⟨_,_,z,rfl,_⟩
    · rw [gradeLow (p.small o)]
      exact a.down o ((membersOld p (p.small o)).mp t)
    rw [gradeTop]
    exact fun _ => lt_succ.mpr (a.bound ok)
  base := by
    intro u x y g t
    have ok := memberOld p f g t
    rw [gradeLow (p.small ok)]
    rcases g with o|⟨_,_,z,rfl,_⟩
    · rw [gradeLow (p.small o)]
      exact a.base o ((membersOld p (p.small o)).mp t)
    rw [gradeTop]
    intro e
    have l := zero_lt_succ m
    rw [e] at l
    exact (lt_irrefl _ l).elim

#print axioms grades
end LTF.TOP3.Command.Heredity
