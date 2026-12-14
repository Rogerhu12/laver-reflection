import LTF.TOP3.SyntaxShape
import LTF.TOP3.SyntaxBinder
import LTF.TOP3.RelativeTable

/-! An induction on the common bound proves correspondence for all
active addresses of the actual two-place table. Non-formula leaves
have no positive table entry. -/
namespace LTF.TOP3.Command.Env.Binary
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Syntax (tower towerDef Aligned)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d b x y r v a u m X : M}
  {T : Table s t} {P : Slots T h M} {R : M → M → Prop}
  {L : Series T h H l} {p : Finite P b} {raw : M → M → M → Prop}

private theorem limits {k : Nat} (f : lt (LTF.H.pack k [x,y]) d) :
    lt x d ∧ lt y d :=
  ⟨lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) f,
    lt_trans (lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) (snd_lt_pair ..)) f⟩

private theorem unlisted {i j w : M} (e : table L P raw d b a (addr i j w)) :
    (∃ x y, a = equal x y) ∨ (∃ x y, a = LTF.H.pack 1 [x,y]) := by
  rcases e with ⟨_,_,_,x,y,_,_,_,k,_⟩|⟨_,_,_,x,y,_,_,_,k,_⟩
  · exact .inl ⟨x,y,k⟩
  exact .inr ⟨x,y,k⟩

private theorem relLeaf (g : Command.Good L (edit p d) (table L P raw d b) v d)
    (f : lt a d) (k : lt u d) (e : Aligned R m a u) (small : ¬Height.Nonleaf a) :
    Relates L (slots p d) v (Coupled d b R) a u := by
  by_cases eq : ∃ i j, a = equal i j
  · obtain ⟨x,y,rfl⟩ := eq
    obtain ⟨z,w,rfl⟩ := e.equalShape.mp ⟨x,y,rfl⟩
    exact (lookup g).eqMatch f k
      (fun _ _ h => h _ _ (limits f).1 (limits k).1 e.pairArgs.1)
      (fun _ _ h => h _ _ (limits f).2 (limits k).2 e.pairArgs.2)
  by_cases mem : ∃ i j, a = LTF.H.pack 1 [i,j]
  · obtain ⟨x,y,rfl⟩ := mem
    obtain ⟨z,w,rfl⟩ := e.memberShape.mp ⟨x,y,rfl⟩
    exact (lookup g).memMatch f k
      (fun _ _ h => h _ _ (limits f).1 (limits k).1 e.pairArgs.1)
      (fun _ _ h => h _ _ (limits f).2 (limits k).2 e.pairArgs.2)
  have same : depth a = depth u := (depthLeaf small).trans (depthLeaf (e.leaf small)).symm
  refine ⟨same,?_⟩
  intro i j x y h q _
  rw [same] at q
  rw [g.atLeaf f small h,g.atLeaf k (e.leaf small) q]
  exact ⟨fun t => Or.elim (unlisted t) (fun z => (eq z).elim) (fun z => (mem z).elim),
    fun t => Or.elim (unlisted t)
      (fun z => (eq (e.equalShape.mpr z)).elim)
      (fun z => (mem (e.memberShape.mpr z)).elim)⟩

private def AlignedAt (c : Chain T h H l X) (p : Finite P b) (v d : M)
    (R : M → M → Prop) (m : M) :=
  ∀ a u z, tower (S m) = z → lt a z → lt a d → lt u d → Aligned R m a u →
    Relates c.series (slots p d) v (Coupled d b R) a u

private theorem alignedAtDef (c : Chain T h H l X) (p : Finite P b)
    (v d : M) (r : Definable₂ R) : Definable (AlignedAt c p v d R) := by
  have f := towerDef (M := M)
  have q := relationDef c p d v (coupledDef d b r)
  have e := Syntax.alignedDef r
  unfold Definable AlignedAt S
  repeat' first
    | apply app₂ f
    | apply app₂ q
    | apply app₄ (R := fun n a u (_ : M) => Aligned R n a u) (l := fun _ => num 0) e
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem transfer {c : Chain T h H l X}
    (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
    (hd : lt d H) (r : Definable₂ R) (inj : PartialBijection R)
    (size : lt a (tower (S m))) (f : lt a d) (k : lt u d) (e : Aligned R m a u) :
    Relates c.series (slots p d) v (Coupled d b R) a u := by
  suffices AlignedAt c p v d R m from this a u _ rfl size f k e
  apply induction_on m (alignedAtDef c p v d r)
  · intro a u z h low f k e
    rw [← h,Syntax.rise,Syntax.start,pow_zero,numeral 0] at low
    have zero : le a (num 0) := lt_succ.mp low
    refine relLeaf g f k e ?_
    rintro (⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;>
      exact not_lt_of_le zero (pair_pos ..)
  intro n ih a u z h low f k e
  rw [← h] at low
  by_cases node : Height.Nonleaf a
  · rcases node with ⟨x,rfl⟩|⟨x,y,rfl⟩|⟨i,x,rfl⟩
    · obtain ⟨b,rfl⟩ := e.flipShape.mp ⟨x,rfl⟩
      exact Relates.flip g hd (coupledMove p d R) f k
        (ih _ _ _ rfl (Syntax.smallerNeg low) (lt_trans (Height.negSmall _) f)
          (lt_trans (Height.negSmall _) k) e.underFlip)
    · obtain ⟨i,j,rfl⟩ := e.arrowShape.mp ⟨x,y,rfl⟩
      obtain ⟨s,t⟩ := Syntax.smallerArrow low
      obtain ⟨q,r⟩ := e.underImp
      exact Relates.imply g hd (coupledMove p d R) f k
        (ih _ _ _ rfl s (lt_trans (Height.left ..) f) (lt_trans (Height.left ..) k) q)
        (ih _ _ _ rfl t (lt_trans (Height.right ..) f) (lt_trans (Height.right ..) k) r)
    obtain ⟨j,y,rfl⟩ := e.quantShape.mp ⟨i,x,rfl⟩
    exact quantifyBoth g hd inj e.underBinder.1 f k
      (ih _ _ _ rfl (Syntax.smallerAll low) (lt_trans (Height.sub ..) f)
        (lt_trans (Height.sub ..) k) e.underBinder.2)
  exact relLeaf g f k e node

#print axioms transfer
end LTF.TOP3.Command.Env.Binary
