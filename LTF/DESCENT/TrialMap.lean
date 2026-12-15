import LTF.H6.Assignment
import LTF.TOP3.EnvEdit
import LTF.TOP3.OrbitPoints

/-! Read a coded assignment of names at one point of a trial.
The domain of the PA assignment uses Lookup and its default of one.
The trial graph has its actual width d. For oversized names only, the
map leaves the corresponding entry unchanged. In-range queries and
all their designated counterexamples avoid this fallback. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y z r n k : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}

def Fits (e d : M) := ∀ i x, Lookup e i x → lt x d

/-- Only tag zero is reserved for logical witnesses. Tags one through
four remain free for the common shift, orbit, cuts and graph names. -/
def fresh (a : M) := pair (num 0) (S a)

theorem freshNe {tag : Nat} (h : tag ≠ 0) (a i : M) : fresh a ≠ pair (num tag) i :=
  fun eq => h (num_inj.mp (pair_inj eq).1.symm)

theorem defaultBelow (a : M) : lt (num 1) (fresh a) := by
  rw [numeral 0]
  exact lt_of_le_of_lt (succ_le_of_lt (zero_lt_succ a)) (snd_lt_pair ..)

theorem smallName (h : Lookup e i x) : lt x e ∨ x = num 1 := by
  by_cases z : Gets e i x
  · obtain ⟨y,_,k⟩ := z
    exact .inl (lt_of_lt_of_le (fst_lt_pair x y) (lt_succ.mp k.2.1))
  exact .inr (h z).2

theorem freshAbove (a : M) : lt a (fresh a) := lt_trans (lt_succ_self _) (snd_lt_pair ..)

theorem freshIncreases (h : lt a b) : lt (fresh a) (fresh b) :=
  mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left (succ_lt_succ h) zero_lt_two) _) (two_pow_pos _)

theorem fits {a : M} (h : lt e a) : Fits e (fresh a) := by
  intro i x g
  rcases smallName g with m | rfl
  · exact lt_trans (lt_trans m h) (freshAbove _)
  exact defaultBelow _

theorem Fits.raise (h : Fits e a) (m : lt a b) : Fits e b :=
  fun i x g => lt_trans (h i x g) m

theorem Fits.change (h : Fits e d) (m : lt x d) (g : Change e i x f) : Fits f d := by
  intro j y r
  by_cases eq : j = i
  · subst j
    rw [unique r g.1]
    exact m
  obtain ⟨z,hz⟩ := existsLookup e j
  rw [unique r (g.2 j eq z hz)]
  exact h j z hz

def Index (d e i j : M) :=
  (Lookup e i j ∧ lt j d) ∨ ((∀ y, Lookup e i y → ¬ lt y d) ∧ j = i)

theorem indexAt (h : Lookup e i j) (b : lt j d) : Index d e i x ↔ x = j := by
  constructor
  · rintro (⟨q,_⟩|⟨q,_⟩)
    · exact unique q h
    exact (q j h b).elim
  rintro rfl
  exact .inl ⟨h,b⟩

theorem indexExists (e : M) (low : lt i d) :
    ∃ j, lt j d ∧ ∀ x, Index d e i x ↔ x = j := by
  obtain ⟨j,h⟩ := existsLookup e i
  by_cases ok : lt j d
  · exact ⟨j,ok,fun _ => indexAt h ok⟩
  have large (x : M) (q : Lookup e i x) : ¬ lt x d := by
    rw [unique q h]
    exact ok
  exact ⟨i,low,fun x => ⟨fun t => (t.resolve_left (fun p => large x p.1 p.2)).2,
    fun eq => .inr ⟨large,eq⟩⟩⟩

def Selects (d b e a f : M) := Env.Normal d b f ∧
  ∀ i x, Env.At d b f i x ↔ lt i d ∧ lt x b ∧ ∃ j, Index d e i j ∧ Env.At d b a j x

theorem dpIndex {n : Nat} {E I J : (Fin n → M) → M} (d : M)
    (he : DT E) (hi : DT I) (hj : DT J) :
    DP (fun σ => Index d (E σ) (I σ) (J σ)) := by
  have q : Definable₄ (fun e i j (_ : M) => Index d e i j) := by
    unfold Definable₄ Index
    repeat' first
      | apply dpLookup
      | apply dp_or
      | apply dp_and
      | apply dp_all
      | apply dp_not
      | apply dp_imp
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
  exact app₄ (R := fun e i j (_ : M) => Index d e i j) (l := fun _ => num 0)
    q he hi hj (dt_const (num 0))

theorem selectExists (d b e a : M) : ∃ f, Selects d b e a f := by
  have q : Definable₂ (fun i x => ∃ j, Index d e i j ∧ Env.At d b a j x) := by
    unfold Definable₂
    apply dp_ex
    exact dp_and (dpIndex d (dt_const _) (dt_var 1) (dt_var 0))
      (Env.dpAt (dt_const _) (dt_var 0) (dt_var 2))
  obtain ⟨f,normal,_,rows⟩ := Env.graph q d b
  exact ⟨f,normal,rows⟩

noncomputable def project (d b e a : M) := Classical.choose (selectExists d b e a)

theorem selected (d b e a : M) : Selects d b e a (project d b e a) :=
  Classical.choose_spec (selectExists d b e a)

theorem projectIff : project d b e a = f ↔ Selects d b e a f := by
  have q := selected d b e a
  exact ⟨fun eq => eq ▸ q,fun r =>
    q.1.unique r.1 (fun i x => (q.2 i x).trans (r.2 i x).symm)⟩

theorem projectDef (d b : M) :
    Definable₄ (fun e a f (_ : M) => project d b e a = f) := by
  simp only [projectIff]
  unfold Definable₄ Selects
  repeat' first
    | apply app₁ (Env.normalDef d b)
    | apply dpIndex
    | apply Env.dpAt
    | apply dp_all
    | apply dp_ex
    | apply dp_iff
    | apply dp_and
    | apply dp_lt
    | apply dt_var
    | apply dt_const

theorem projectRead (hi : lt i d) (idx : ∀ z, Index d e i z ↔ z = j) :
    Env.At d b (project d b e a) i x ↔ Env.At d b a j x := by
  rw [(selected d b e a).2]
  constructor
  · rintro ⟨_,_,z,k,q⟩
    rwa [← (idx z).mp k]
  exact fun q => ⟨hi,q.2.1,j,(idx j).mpr rfl,q⟩

theorem fromName (hi : lt i d) (fit : Fits e d) (g : Lookup e i j) :
    Env.At d b (project d b e a) i x ↔ Env.At d b a j x :=
  projectRead hi (fun _ => indexAt g (fit i j g))

theorem projectGood (e : M) (g : Env.Good P d b u a) :
    Env.Good P d b u (project d b e a) := by
  refine ⟨(selected d b e a).1,?_,?_⟩
  · intro i low
    obtain ⟨j,l,k⟩ := indexExists e low
    obtain ⟨x,hx⟩ := g.get l
    exact ⟨x,(projectRead low k).mpr hx⟩
  intro i x hx
  obtain ⟨j,_,k⟩ := indexExists e hx.1
  have r := (projectRead hx.1 k).mp hx
  exact ⟨g.ok r,fun y hy => g.unique r ((projectRead hx.1 k).mp hy)⟩

theorem projectPush (p : Env.Finite P b) (d e a j : M) :
    project d b e (Env.act p d j a) = Env.act p d j (project d b e a) := by
  apply (selected _ _ _ _).1.unique (Env.acts p d j _).1
  intro i y
  by_cases low : lt i d
  · obtain ⟨r,l,k⟩ := indexExists e low
    rw [projectRead low k,(Env.acts p d j a).2,(Env.acts p d j (project d b e a)).2]
    simp only [projectRead low k,low,l]
  exact ⟨fun w => (low w.1).elim,fun w => (low w.1).elim⟩

#print axioms projectDef
#print axioms projectPush
end LTF.DESCENT.Trial
