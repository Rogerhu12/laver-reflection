import LTF.TOP3.OrbitActive

/-! Total graphs for column coordinates. The actual Act predicate
omits the saturated output. The numerical missing value is s even
at an index outside the source column. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Digit dpAct)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X r i j x B : M}
  {T : Table s t} {P : Slots T h M}
  {m : Nat} {a b f g : (Fin m → M) → M}

def ActionAt (T : Table s t) (j x y : M) := lt j (pow (num 2) s) ∧ T.action j x = y

private theorem actionFull (T : Table s t) (j x y : M) :
    ActionAt T j x y ↔ lt j (pow (num 2) s) ∧
      (Act s t j x y ∨ (¬ ∃ z, Act s t j x z) ∧ y = s) := by
  have raw (q : lt j (pow (num 2) s)) (k : lt (T.action j x) s) :
      Act s t j x (T.action j x) := by
    have low : lt x s := by
      by_cases h : lt x s
      · exact h
      rw [T.action_full (le_of_not_lt h) j] at k
      exact (lt_irrefl _ k).elim
    exact (T.graph q _ _).mpr ⟨low,k,rfl⟩
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q,?_⟩
    rcases T.action_bound j x with k|k
    · exact .inl (raw q k)
    right
    refine ⟨?_,k⟩
    rintro ⟨z,e⟩
    obtain ⟨_,u,v⟩ := (T.graph q _ _).mp e
    rw [← v,k] at u
    exact lt_irrefl _ u
  · rintro ⟨q,v|⟨no,rfl⟩⟩
    · exact ⟨q,((T.graph q _ _).mp v).2.2⟩
    · exact ⟨q,le_antisymm (T.action_bound j x)
        (le_of_not_lt (fun k => no ⟨_,raw q k⟩))⟩

theorem dpActionAt (ua : DT a) (ub : DT b) (uf : DT f) :
    DP (fun z => ActionAt T (a z) (b z) (f z)) := by
  simp only [actionFull]
  exact dp_and (dp_lt ua (dt_const _)) (dp_or (dpAct ua ub uf)
    (dp_and (by
      have d : Definable₂ (fun x y => ¬ ∃ z, Act s t x y z) := by
        unfold Definable₂
        apply dp_not
        apply dp_ex
        apply dpAct <;> apply dt_var
      exact app₂ d ua ub) (dp_eq uf (dt_const _))))

theorem dpRow (ua : DT a) : DP (fun z => Row T h (a z)) := by
  have d : Definable (Row T h) := by
    have eq : Row T h = (fun j => lt j (pow (num 2) s) ∧
        ∀ x, lt x h → ActionAt T j x x) := by
      funext j
      exact propext ⟨fun u => ⟨u.small,fun x hx => ⟨u.small,u.fix x hx⟩⟩,
        fun u => ⟨u.1,fun x hx => (u.2 x hx).2⟩⟩
    rw [eq]
    unfold Definable
    repeat' first
      | apply dpActionAt
      | apply dp_and
      | apply dp_all
      | apply dp_imp
      | apply dp_lt
      | apply dt_var
      | apply dt_const
  exact app₁ d ua

private theorem rawRead (s u i y : M) :
    read s u i = y ↔ Digit s u i y ∨ (¬ ∃ z, Digit s u i z) ∧ y = num 0 := by
  constructor
  · rintro rfl
    by_cases h : ∃ z, Digit s u i z
    · obtain ⟨z,g⟩ := h
      rw [read_eq g]
      exact .inl g
    · exact .inr ⟨h,by rw [read,dif_neg h]⟩
  · rintro (g|⟨h,rfl⟩)
    · exact read_eq g
    · rw [read,dif_neg h]

private theorem dpReadAt (ua : DT a) (ub : DT b) (uf : DT f) (ug : DT g) :
    DP (fun z => read (a z) (b z) (f z) = g z) := by
  have d : Definable₄ (fun x u i y : M => read x u i = y) := by
    unfold Definable₄
    simp only [rawRead]
    repeat' first
      | apply dpDigitAt
      | apply dp_or
      | apply dp_and
      | apply dp_not
      | apply dp_ex
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  exact app₄ d ua ub uf ug

def Coord (L : Series T h H l) (i j r y : M) := ActionAt T j (L.col i r) y

theorem coordDef (c : Chain T h H l X) : Definable₄ (Coord c.series) := by
  have eq : Coord c.series = (fun i j r y => ∃ v u,
      read (pow s (S H)) X i = v ∧ read s v r = u ∧ ActionAt T j u y) := by
    funext i j r y
    apply propext
    exact ⟨fun h => ⟨_,_,rfl,rfl,h⟩,fun ⟨_,_,rfl,rfl,g⟩ => g⟩
  rw [eq]
  unfold Definable₄
  repeat' first
    | apply dpReadAt
    | apply dpActionAt
    | apply dp_ex
    | apply dp_and
    | apply dt_var
    | apply dt_const

theorem activeDef (c : Chain T h H l X) (p : Env.Finite P B) :
    Definable₄ (Active c.series P) := by
  have eq : Active c.series P = (fun r i j x => le i l ∧ Row T h j ∧
      ∃ u v, Coord c.series i j r u ∧ lt u s ∧ Coord c.series i j (num 0) v ∧ P.ok v x) := by
    funext r i j x
    apply propext
    constructor
    · rintro ⟨hi,hj,z,g⟩
      exact ⟨hi,hj,_,_,⟨hj.small,rfl⟩,z,⟨hj.small,rfl⟩,g⟩
    · rintro ⟨hi,hj,_,_,⟨_,rfl⟩,z,⟨_,rfl⟩,g⟩
      exact ⟨hi,hj,z,g⟩
  rw [eq]
  unfold Definable₄ le
  repeat' first
    | apply app₄ (coordDef c)
    | apply app₂ p.dom
    | apply dpRow
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_var
    | apply dt_const

#print axioms activeDef
end LTF.TOP3.Command
