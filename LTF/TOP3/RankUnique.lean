import LTF.TOP3.RankRead

/-! The paired functions have graphs over PA at every internal code. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {K a b c d e g h i j k m n p q r t u v w x y z : M}

theorem unique (p : Graph c x y) (q : Graph c u v) : x = u ∧ y = v := by
  let A := fun t : M => ∀ a b i j, Graph t a b → Graph t i j → a = i ∧ b = j
  have da : Definable A := by
    unfold Definable A
    repeat' first
      | apply dpGraph
      | apply dp_all
      | apply dp_imp
      | apply dp_and
      | apply dp_eq
      | apply dt_var
  suffices A c from this x y u v p q
  apply strong_induction_on c da
  intro t ih a b i j h k
  by_cases n : Nonleaf t
  · rcases n with ⟨r,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩
    · have f := ih r (Height.negSmall _) _ _ _ _ (readFlip h) (readFlip k)
      exact ⟨f.2,f.1⟩
    · obtain ⟨a₁,b₁,a₂,b₂,l,r',s₁,s₂⟩ := readImp h
      obtain ⟨u₁,v₁,u₂,v₂,m,p',t₁,t₂⟩ := readImp k
      obtain ⟨rfl,rfl⟩ := ih r (Height.left ..) _ _ _ _ l m
      obtain ⟨rfl,rfl⟩ := ih s (Height.right ..) _ _ _ _ r' p'
      exact ⟨s₁.unique t₁,s₂.unique t₂⟩
    obtain ⟨_,l,z⟩ := readAll h
    obtain ⟨_,r',e⟩ := readAll k
    have eq := (ih s (Height.sub ..) _ _ _ _ l r').2
    exact ⟨z.trans ((congrArg S eq).trans e.symm),eq⟩
  have r := readLeaf h n
  have s := readLeaf k n
  exact ⟨r.1.trans s.1.symm,r.2.trans s.2.symm⟩

noncomputable def yes (c : M) := Classical.choose (total c)
noncomputable def no (c : M) := Classical.choose (Classical.choose_spec (total c))

theorem value (c : M) : Graph c (yes c) (no c) :=
  Classical.choose_spec (Classical.choose_spec (total c))

theorem yesDef : Definable₂ (fun c x : M => yes c = x) := by
  have eq : (fun c x : M => yes c = x) = fun c x => ∃ y, Graph c x y := by
    funext c x
    exact propext ⟨by rintro rfl; exact ⟨_,value c⟩,
      fun ⟨_,h⟩ => (unique (value c) h).1⟩
  rw [eq]
  unfold Definable₂
  exact dp_ex (dpGraph (dt_var 1) (dt_var 2) (dt_var 0))

theorem noDef : Definable₂ (fun c x : M => no c = x) := by
  have eq : (fun c x : M => no c = x) = fun c x => ∃ y, Graph c y x := by
    funext c x
    exact propext ⟨by rintro rfl; exact ⟨_,value c⟩,
      fun ⟨_,h⟩ => (unique (value c) h).2⟩
  rw [eq]
  unfold Definable₂
  exact dp_ex (dpGraph (dt_var 1) (dt_var 0) (dt_var 2))

#print axioms unique
#print axioms yesDef
#print axioms noDef
end LTF.TOP3.Command.Age.Rank
