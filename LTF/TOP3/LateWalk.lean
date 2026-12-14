import LTF.TOP3.LateRead
import LTF.TOP3.EnvRead

/-! An internal walk is an actual bounded row table. There is
exactly one row at each internal time, beginning with row zero.
The adjacent columns are the indicated images of the initial column. -/
namespace LTF.TOP3.Command.Late
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X K i j k n w : M}
    {T : Table s t} {L : Series T h H l}

def Walk (L : Series T h H l) (K n j : M) :=
  ∃ w, let R := Env.At (S n) (pow (num 2) s) w
       R (num 0) (num 0) ∧ R n j ∧
       (∀ i, lt i (S n) → ∃ x, R i x) ∧
       (∀ i x y, R i x → R i y → x = y) ∧
       ∀ i x y, R i x → R (S i) y → le K H ∧ Link L K x y

theorem walkDef (c : Chain T h H l X) (K : M) : Definable₂ (Walk c.series K) := by
  unfold Definable₂
  simp only [Walk,Env.At]
  repeat' first
    | apply dpLink c
    | apply dp_mark
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem start (L : Series T h H l) (K : M) : Walk L K (num 0) (num 0) := by
  have d : Definable₂ (fun _ x : M => x = num 0) := dp_eq (dt_var 1) (dt_const _)
  obtain ⟨w,_,_,g⟩ := Env.graph d (S (num 0)) (pow (num 2) s)
  have z := (g (num 0) (num 0)).mpr ⟨zero_lt_succ _,two_pow_pos _,rfl⟩
  refine ⟨w,z,z,fun i b => ⟨_,(g i _).mpr ⟨b,two_pow_pos _,rfl⟩⟩,?_,?_⟩
  · intro i x y a b
    exact ((g i _).mp a).2.2.trans ((g i _).mp b).2.2.symm
  intro i x y _ b
  have low := lt_succ.mp b.1
  exact (not_lt_of_le low (zero_lt_succ _)).elim

theorem extend (a : Walk L K n j) (low : le K H) (e : Link L K j k) :
    Walk L K (S n) k := by
  obtain ⟨w,z,last,total,unique,steps⟩ := a
  let Q := fun i x => Env.At (S n) (pow (num 2) s) w i x ∨ i = S n ∧ x = k
  have d : Definable₂ Q := by
    unfold Definable₂ Q
    exact dp_or (Env.dpAt (dt_const _) (dt_var 0) (dt_var 1))
      (dp_and (dp_eq (dt_var 0) (dt_const _)) (dp_eq (dt_var 1) (dt_const _)))
  obtain ⟨v,_,_,g⟩ := Env.graph d (S (S n)) (pow (num 2) s)
  let R := Env.At (S (S n)) (pow (num 2) s) v
  have old {i x} (a : Env.At (S n) (pow (num 2) s) w i x) : R i x :=
    (g _ _).mpr ⟨lt_trans a.1 (lt_succ_self _),a.2.1,.inl a⟩
  have endAt : R (S n) k := (g _ _).mpr ⟨lt_succ_self _,e.2.1.small,.inr ⟨rfl,rfl⟩⟩
  have parts {i x} (p : R i x) : Q i x := ((g i x).mp p).2.2
  refine ⟨v,old z,endAt,?_,?_,?_⟩
  · intro i b
    rcases lt_succ.mp b with t | rfl
    · obtain ⟨x,h⟩ := total i t
      exact ⟨x,old h⟩
    exact ⟨_,endAt⟩
  · intro i x y p q
    rcases parts p with p|⟨u,rfl⟩ <;> rcases parts q with q|⟨f,rfl⟩
    · exact unique i x y p q
    · have bad := p.1
      rw [f] at bad
      exact (lt_irrefl _ bad).elim
    · have bad := q.1
      rw [u] at bad
      exact (lt_irrefl _ bad).elim
    · rfl
  intro i x y p q
  have prior : Env.At (S n) (pow (num 2) s) w i x := by
    rcases parts p with a|⟨rfl,_⟩
    · exact a
    exact (lt_irrefl _ q.1).elim
  rcases parts q with a|⟨u,rfl⟩
  · exact steps i x y prior a
  have eq := succ_inj u
  subst i
  rw [unique _ _ _ prior last]
  exact ⟨low,e⟩

#print axioms walkDef
#print axioms extend
end LTF.TOP3.Command.Late
