import LTF.TOP2.LanguageChartsAtom

/-!
# Local separation on every transitive member of the ambient stage

The values of bound variables range over V and the chart witnesses
range over W. All fixed arguments retain their original values, even
when they lie outside W. The only additional stage test used by the
chart construction is the previous-stage test.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.Fm (setAt)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {W V l : α} {m i : Nat}

namespace Chart
variable (C : Chart r W V)

private def Coordinate (m : Nat) (f : Env r V → α) :=
  (∃ a, f = fun _ => a) ∨ ∃ i, i < m ∧ f = fun v => (v i).val

private theorem Coordinate.old {f : Env r V → α} (h : Coordinate m f)
    (u : Env r V) (x : Point r V) : f (bind u m x) = f u := by
  rcases h with ⟨a,rfl⟩|⟨i,hi,rfl⟩
  · rfl
  · simp only [bind,if_neg (Nat.ne_of_lt hi)]

private theorem Coordinate.more {f : Env r V → α} (h : Coordinate m f) :
    Coordinate (m+1) f := by
  rcases h with a|⟨i,hi,e⟩
  · exact .inl a
  · exact .inr ⟨i,Nat.lt_succ_of_lt hi,e⟩

private theorem constTest (m : Nat) (p : Prop) : C.Select m (fun _ => p) := by
  by_cases yes : p
  · exact ⟨W,fun _ _ h => ⟨fun _ => yes,fun _ => h.inside⟩⟩
  · obtain ⟨D,row⟩ := C.data.diff W W
    exact ⟨D,fun _ s _ => (row s).trans
      ⟨fun e => (e.2 e.1).elim,fun e => (yes e).elim⟩⟩

private theorem pointTest (hi : i < m) (a : α) :
    C.Select m (fun v => (v i).val = a) := by
  obtain ⟨A,one⟩ := C.data.rows.two a a
  exact (C.parameter hi A).congr (fun _ => (one _).trans
    ⟨fun h => h.elim id id,Or.inl⟩)

private theorem equalityTest {f g : Env r V → α} (a : Coordinate m f) (b : Coordinate m g) :
    C.Select m (fun v => f v = g v) := by
  rcases a with ⟨x,rfl⟩|⟨i,hi,rfl⟩ <;> rcases b with ⟨y,rfl⟩|⟨j,hj,rfl⟩
  · exact C.constTest m (x = y)
  · exact (C.pointTest hj x).congr (fun _ => eq_comm)
  · exact C.pointTest hi y
  · exact C.equal hi hj

private theorem predecessor (a : α) (hi : i < m) :
    C.Select m (fun v => r a (v i).val) := by
  have last := Nat.lt_succ_self m
  have test := (C.pointTest last a).conj (C.element last (Nat.lt_succ_of_lt hi))
  apply test.ex.congr
  intro v
  simp only [bind,if_pos rfl,if_neg (Nat.ne_of_lt hi)]
  exact ⟨fun ⟨x,e,h⟩ => e ▸ h,fun h => ⟨⟨a,C.closed _ (v i).property _ h⟩,rfl,h⟩⟩

private theorem memberTest {f g : Env r V → α} (a : Coordinate m f) (b : Coordinate m g) :
    C.Select m (fun v => r (f v) (g v)) := by
  rcases a with ⟨x,rfl⟩|⟨i,hi,rfl⟩ <;> rcases b with ⟨y,rfl⟩|⟨j,hj,rfl⟩
  · exact C.constTest m (r x y)
  · exact C.predecessor x hj
  · exact C.parameter hi y
  · exact C.element hi hj

private theorem formula (p : B.Fm) (σ : Env r V → Nat → α)
    (slots : ∀ j, Coordinate m (fun v => σ v j)) :
    C.Select m (fun v => Local r V (σ v) p) := by
  induction p generalizing m σ with
  | eq i j => exact C.equalityTest (slots i) (slots j)
  | mem i j => exact C.memberTest (slots i) (slots j)
  | neg p ih => exact (ih σ slots).neg
  | imp p q ih jh =>
    apply ((ih σ slots).conj (jh σ slots).neg).neg.congr
    intro v
    exact ⟨fun no a => Classical.byContradiction fun bad => no ⟨a,bad⟩,
      fun h bad => bad.2 (h bad.1)⟩
  | all i p ih =>
    let τ := fun v : Env r V => setAt (σ v) i (v m).val
    have ext (j : Nat) : Coordinate (m+1) (fun v => τ v j) := by
      by_cases e : j = i
      · simp only [τ,setAt,if_pos e]
        exact .inr ⟨m,Nat.lt_succ_self m,rfl⟩
      · simp only [τ,setAt,if_neg e]
        exact (slots j).more
    apply (ih (m := m+1) τ ext).all.congr
    intro v
    change (∀ x, Local r V (τ (bind v m x)) p) ↔
      ∀ x : Point r V, Local r V (setAt (σ v) i x.val) p
    apply forall_congr'
    intro x
    have old : σ (bind v m x) = σ v := funext fun j => (slots j).old v x
    have last : bind v m x m = x := by simp only [bind,if_pos rfl]
    have env : τ (bind v m x) = setAt (σ v) i x.val := by
      unfold τ
      rw [old,last]
    exact Iff.of_eq (congrArg (fun θ => Local r V θ p) env)

include C in
theorem rows : LocalRows r V := by
  intro p θ
  let σ := fun v : Env r V => setAt θ 0 (v 0).val
  have names (j : Nat) : Coordinate 1 (fun v => σ v j) := by
    by_cases e : j = 0
    · simp only [σ,setAt,if_pos e]
      exact .inr ⟨0,Nat.lt_succ_self 0,rfl⟩
    · simp only [σ,setAt,if_neg e]
      exact .inl ⟨θ j,rfl⟩
  exact Select.finish (T := fun x => Local r V (setAt θ 0 x) p) (C.formula p σ names)

end Chart

/-- No rank or limit assumption on V. If V is empty, its own row
already witnesses every instance of local separation. -/
theorem Data.localOn (d : Data r W) (prev : Previous r)
    (asymm : ∀ x y, r x y → ¬ r y x) (lim : G.Limit r l) (stage : Stage r l W)
    (hv : r V W) (closed : G.Closed r V) : LocalRows r V := by
  by_cases existsPoint : ∃ x, r x V
  · obtain ⟨x,hx⟩ := existsPoint
    obtain ⟨c⟩ := d.palette lim stage asymm hv closed
    exact Chart.rows (show Chart r W V from ⟨c,d,prev,asymm,hv,closed,⟨x,hx⟩⟩)
  · intro p θ
    exact ⟨V,fun x => ⟨fun h => (existsPoint ⟨x,h⟩).elim,And.left⟩⟩

#print axioms Chart.rows
#print axioms Data.localOn
end LTF.TOP2.RangeCut
