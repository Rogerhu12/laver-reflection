import LTF.TOP3.HeightTable

/-! The command depth counts a node's rejections without looking at
variable names. Both the function and its bound cover all internal
codes, including those outside the formula grammar. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open Height (Read Good existsGood)
variable {M : Type} [Ops M] [IsPA M] {t n c y : M}

def HasDepth (c y : M) := ∃ t, Good t (S c) ∧ Read t c y

theorem hasDepth (c : M) : ∃ y, HasDepth c y := by
  obtain ⟨v,g⟩ := existsGood (S c)
  obtain ⟨y,h⟩ := (g c (lt_succ_self _)).1
  exact ⟨y,v,g,h⟩

noncomputable def depth (c : M) := Classical.choose (hasDepth c)

theorem depthSpec (c : M) : HasDepth c (depth c) := Classical.choose_spec (hasDepth c)

theorem depthLow (c : M) : le (depth c) (S c) := by
  obtain ⟨_,_,h⟩ := depthSpec c
  exact h.1

theorem depthRead (g : Good t n) (p : lt c n) (a : Read t c y) : y = depth c := by
  obtain ⟨_,k,h⟩ := depthSpec c
  exact Height.agree g k p (lt_succ_self _) a h

theorem depthIff : HasDepth c y ↔ y = depth c := by
  constructor
  · rintro ⟨_,g,r⟩
    exact depthRead g (lt_succ_self _) r
  · rintro rfl
    exact depthSpec c

theorem depthDef : Definable₂ (fun c v : M => v = depth c) := by
  have f := Height.goodDef (M := M)
  have eq : (fun c v : M => v = depth c) = HasDepth := by
    funext c v
    exact propext depthIff.symm
  rw [eq]
  unfold Definable₂ HasDepth S
  repeat' first
    | apply Height.dpRead
    | apply app₂ f
    | apply dp_ex
    | apply dp_and
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem depthNeg (a : M) : depth (opposite a) = S (depth a) := by
  obtain ⟨_,g,h⟩ := depthSpec (opposite a)
  obtain ⟨x,r,e⟩ := Height.negRow ((g _ (lt_succ_self _)).2 _ h)
  exact e.trans (congrArg S (depthRead g (lt_trans (Height.negSmall _) (lt_succ_self _)) r))

theorem depthImp (a b : M) :
    depth (arrow a b) = S (S (add (depth a) (depth b))) := by
  obtain ⟨_,g,h⟩ := depthSpec (arrow a b)
  obtain ⟨x,z,p,q,e⟩ := Height.impRow ((g _ (lt_succ_self _)).2 _ h)
  rw [e,depthRead g (lt_trans (Height.left ..) (lt_succ_self _)) p,
    depthRead g (lt_trans (Height.right ..) (lt_succ_self _)) q]

theorem depthAll (i a : M) : depth (quant i a) = S (S (depth a)) := by
  obtain ⟨_,g,h⟩ := depthSpec (quant i a)
  obtain ⟨x,p,e⟩ := Height.allRow ((g _ (lt_succ_self _)).2 _ h)
  rw [e,depthRead g (lt_trans (Height.sub ..) (lt_succ_self _)) p]

theorem depthLeaf (h : ¬ Height.Nonleaf c) : depth c = num 1 := by
  obtain ⟨_,g,r⟩ := depthSpec c
  exact Height.leafRow ((g _ (lt_succ_self _)).2 _ r) h

private theorem depthAtom (i : Nat) (l : i < 2) (x y : M) :
    depth (H.pack i [x,y]) = num 1 := by
  apply depthLeaf
  rintro (⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩)
  · have e : i = 2 := num_inj.mp (pair_inj h).1
    omega
  · have e : i = 3 := num_inj.mp (pair_inj h).1
    omega
  · have e : i = 4 := num_inj.mp (pair_inj h).1
    omega

theorem depthEq (x y : M) : depth (equal x y) = num 1 := depthAtom 0 (by decide) x y

theorem depthMem (x y : M) : depth (H.pack 1 [x,y]) = num 1 := depthAtom 1 (by decide) x y

#print axioms depthLow
#print axioms depthDef
#print axioms depthNeg
#print axioms depthImp
#print axioms depthAll
end LTF.TOP3.Command
