import LTF.TOP2.LanguageLocal

/-!
# Internal numerals and pairs in a transitive level

The two interpretations agree on the indicated typed arguments.
In particular a pair can be decomposed inside W without changing
either of its components.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
open LTF.H6.Atomic (Tagged Node)
variable {α : Type} {r : α → α → Prop} {W : α} {θ : Nat → α} {m : Nat}

theorem local_eq (x y : Fin m) :
    Local r W θ (eq x y).body ↔ θ x = θ y := Iff.rfl

theorem local_mem (x y : Fin m) :
    Local r W θ (mem x y).body ↔ r (θ x) (θ y) := Iff.rfl

theorem local_neg (p : Scoped m) :
    Local r W θ (neg p).body ↔ ¬ Local r W θ p.body := Iff.rfl

theorem local_arr (p q : Scoped m) :
    Local r W θ (arr p q).body ↔ (Local r W θ p.body → Local r W θ q.body) := Iff.rfl

theorem local_conj (p q : Scoped m) :
    Local r W θ (conj p q).body ↔ Local r W θ p.body ∧ Local r W θ q.body := by
  change (¬ (Local r W θ p.body → ¬ Local r W θ q.body)) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction (fun no => h fun a => (no a).elim),
    Classical.byContradiction (fun no => h fun _ => no)⟩,fun t no => no t.1 t.2⟩

theorem local_disj (p q : Scoped m) :
    Local r W θ (disj p q).body ↔ Local r W θ p.body ∨ Local r W θ q.body := by
  change (¬ Local r W θ p.body → Local r W θ q.body) ↔ _
  constructor
  · intro h
    by_cases a : Local r W θ p.body
    · exact .inl a
    · exact .inr (h a)
  · exact fun h => h.resolve_left

theorem local_equiv (p q : Scoped m) :
    Local r W θ (equivF p q).body ↔ (Local r W θ p.body ↔ Local r W θ q.body) := by
  rw [equivF,local_conj,local_arr,local_arr]
  exact ⟨fun a => ⟨a.1,a.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem local_univ (p : Scoped (m+1)) :
    Local r W θ (univ p).body ↔ ∀ x : Point r W, Local r W (setAt θ m x.val) p.body :=
  Iff.rfl

theorem local_ex (p : Scoped (m+1)) :
    Local r W θ (existsF p).body ↔ ∃ x : Point r W, Local r W (setAt θ m x.val) p.body := by
  change (¬ ∀ x : Point r W, ¬ Local r W (setAt θ m x.val) p.body) ↔ _
  exact ⟨fun h => Classical.byContradiction fun no => h fun x hx => no ⟨x,hx⟩,
    fun ⟨x,hx⟩ no => no x hx⟩

theorem local_congr {σ : Nat → α} (p : B.Fm)
    (h : ∀ i, p.free i = true → θ i = σ i) :
    Local r W θ p ↔ Local r W σ p := by
  induction p generalizing θ σ with
  | eq i j | mem i j =>
    simp only [Local,h i (by simp [B.Fm.free]),h j (by simp [B.Fm.free])]
  | neg p ih => exact not_congr (ih h)
  | imp p q ih jh =>
    exact imp_congr (ih fun i hi => h i (by simp [B.Fm.free,hi]))
      (jh fun i hi => h i (by simp [B.Fm.free,hi]))
  | all i p ih =>
    rw [Local,Local]
    apply forall_congr'
    intro x
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [setAt,e]
    · simp only [setAt,ite_eq_right e]
      exact h j (by simp [B.Fm.free,e,hj])

namespace Transitive
variable (cl : G.Closed r W)
include cl

theorem components {p x y : α} (hp : r p W) (h : Pair r p x y) :
    r x W ∧ r y W := by
  obtain ⟨a,b,_,two,outer⟩ := h
  have hb := cl p hp b ((outer b).mpr (.inr rfl))
  exact ⟨cl b hb x ((two x).mpr (.inl rfl)),cl b hb y ((two y).mpr (.inr rfl))⟩

private theorem argument {p a : α} {k : Nat} (hp : r p W)
    (h : Tagged r k p a) : r a W := by
  obtain ⟨_,_,pair⟩ := h
  exact (components cl hp pair).2

theorem inside_double (p x y : Point r W) :
    Doubleton (Inside r W) p x y ↔ Doubleton r p.val x.val y.val := by
  constructor
  · intro h z
    constructor
    · intro e
      let t : Point r W := ⟨z,cl p.val p.property z e⟩
      exact ((h t).mp e).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (e|e)
      · subst z
        exact (h x).mpr (.inl rfl)
      · subst z
        exact (h y).mpr (.inr rfl)
  · exact fun h z => (h z.val).trans
      ⟨fun e => e.imp Subtype.ext Subtype.ext,
        fun e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem inside_pair (p x y : Point r W) :
    Pair (Inside r W) p x y ↔ Pair r p.val x.val y.val := by
  constructor
  · rintro ⟨a,b,s,t,h⟩
    exact ⟨a.val,b.val,(inside_double cl a x x).mp s,(inside_double cl b x y).mp t,
      (inside_double cl p a b).mp h⟩
  · rintro ⟨a,b,s,t,h⟩
    let A : Point r W := ⟨a,cl p.val p.property a ((h a).mpr (.inl rfl))⟩
    let B : Point r W := ⟨b,cl p.val p.property b ((h b).mpr (.inr rfl))⟩
    exact ⟨A,B,(inside_double cl A x x).mpr s,(inside_double cl B x y).mpr t,
      (inside_double cl p A B).mpr h⟩

theorem inside_numeral (k : Nat) (x : Point r W) :
    B.IsNum (Inside r W) k x ↔ B.IsNum r k x.val := by
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun h z e => h ⟨z,cl x.val x.property z e⟩ e
    · exact fun h z => h z.val
  | succ k ih =>
    constructor
    · rintro ⟨a,na,s⟩
      refine ⟨a.val,(ih a).mp na,fun z => ?_⟩
      constructor
      · intro e
        let t : Point r W := ⟨z,cl x.val x.property z e⟩
        exact ((s t).mp e).imp (fun h => h) (congrArg Subtype.val)
      · rintro (e|e)
        · exact (s ⟨z,cl a.val a.property z e⟩).mpr (.inl e)
        · subst z
          exact (s a).mpr (.inr rfl)
    · rintro ⟨a,na,s⟩
      let A : Point r W := ⟨a,cl x.val x.property a ((s a).mpr (.inr rfl))⟩
      refine ⟨A,(ih A).mpr na,fun z => ?_⟩
      exact (s z.val).trans
        ⟨fun e => e.imp id Subtype.ext,fun e => e.imp id (congrArg Subtype.val)⟩

theorem inside_tag (k : Nat) (p a : Point r W) :
    Tagged (Inside r W) k p a ↔ Tagged r k p.val a.val := by
  constructor
  · rintro ⟨t,n,h⟩
    exact ⟨t.val,(inside_numeral cl k t).mp n,(inside_pair cl p t a).mp h⟩
  · rintro ⟨t,n,h⟩
    let T : Point r W := ⟨t,(components cl p.property h).1⟩
    exact ⟨T,(inside_numeral cl k T).mpr n,(inside_pair cl p T a).mpr h⟩

theorem inside_node (k : Nat) (p x y : Point r W) :
    Node (Inside r W) k p x y ↔ Node r k p.val x.val y.val := by
  constructor
  · rintro ⟨a,xy,h⟩
    exact ⟨a.val,(inside_pair cl a x y).mp xy,(inside_tag cl k p a).mp h⟩
  · rintro ⟨a,xy,h⟩
    let A : Point r W := ⟨a,argument cl p.property h⟩
    exact ⟨A,(inside_pair cl A x y).mpr xy,(inside_tag cl k p A).mpr h⟩

end Transitive

variable (d : Data r W)
include d

theorem inside_double (p x y : Point r W) :
    Doubleton (Inside r W) p x y ↔ Doubleton r p.val x.val y.val :=
  Transitive.inside_double d.rank.closed p x y

theorem inside_pair (p x y : Point r W) :
    Pair (Inside r W) p x y ↔ Pair r p.val x.val y.val :=
  Transitive.inside_pair d.rank.closed p x y

theorem inside_numeral (k : Nat) (x : Point r W) :
    B.IsNum (Inside r W) k x ↔ B.IsNum r k x.val :=
  Transitive.inside_numeral d.rank.closed k x

theorem inside_tag (k : Nat) (p a : Point r W) :
    Tagged (Inside r W) k p a ↔ Tagged r k p.val a.val :=
  Transitive.inside_tag d.rank.closed k p a

theorem inside_node (k : Nat) (p x y : Point r W) :
    Node (Inside r W) k p x y ↔ Node r k p.val x.val y.val :=
  Transitive.inside_node d.rank.closed k p x y

theorem local_numeral (k : Nat) (x : Fin m) (hx : r (θ x) W) :
    Local r W θ (LTF.B.ArithGraph.numeral k x).body ↔ B.IsNum r k (θ x) := by
  let X : Point r W := ⟨θ x,hx⟩
  have e : Local r W θ (LTF.B.ArithGraph.numeral k x).body ↔
      Local r W (fun _ => X.val) (LTF.B.ArithGraph.numeral k x).body := by
    apply local_congr
    intro i h
    by_cases a : i = x.val
    · subst i
      rfl
    · change (B.nm k x.val).free i = true at h
      rw [B.nm_free k _ _ a] at h
      contradiction
  exact e.trans ((internal (LTF.B.ArithGraph.numeral k x).body (fun _ => X)).trans
    ((holds_numeral (s := fun _ => X) (r := Inside r W) k x).trans
      (inside_numeral d k X)))

#print axioms inside_node
#print axioms local_numeral
end LTF.TOP2.RangeCut
