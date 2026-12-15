import LTF.RULES.RankPersistent

/-! Boolean closure of a structural-degree family. The finite visit
certificate permits arbitrarily large Boolean combinations of lower
leaves, and introduces no new quantifier leaves. -/
namespace LTF.RULES.RankBoolean
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open RankSlice (Family Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {bound t u v a b c p s e : M} {P : Prop}
variable {D : M → Prop} {W : Choice.Choices M}

def Rule (bound t c : M) :=
  Family bound c ∨ (∃ a, c = negCode a ∧ mark t a (num 0)) ∨
    ∃ a b, c = atom 3 a b ∧ mark t a (num 0) ∧ mark t b (num 0)

def Closed (bound t : M) := ∀ c, mark t c (num 0) → Rule bound t c

def Hull (bound c : M) := ∃ t, mark t c (num 0) ∧ Closed bound t

theorem defined (bound : M) : Definable (Hull bound) := by
  unfold Definable Hull Closed Rule negCode atom
  repeat' first
    | apply app₁ (RankSlice.familyDefined bound)
    | apply dp_mark
    | apply dt_pair
    | apply dt_const
    | apply dt_var
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Rule.mono (row : Rule bound t c)
    (keep : ∀ a, mark t a (num 0) → mark u a (num 0)) : Rule bound u c := by
  rcases row with family | ⟨a,eq,child⟩ | ⟨a,b,eq,left,right⟩
  · exact .inl family
  · exact .inr (.inl ⟨a,eq,keep a child⟩)
  · exact .inr (.inr ⟨a,b,eq,keep a left,keep b right⟩)

theorem empty (bound : M) : Closed bound (num 0 : M) :=
  fun _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim

theorem record (closed : Closed bound t) (row : Rule bound t c) : Hull bound c := by
  obtain ⟨one,spec⟩ := Diagonal.singleton c (num 0)
  obtain ⟨out,join⟩ := Join.combine t one
  have keep : ∀ a, mark t a (num 0) → mark out a (num 0) :=
    fun a hit => (join a (num 0)).mpr (.inl hit)
  refine ⟨out,(join c (num 0)).mpr (.inr ((spec c (num 0)).mpr ⟨rfl,rfl⟩)),?_⟩
  intro a hit
  rcases (join a (num 0)).mp hit with old | new
  · exact (closed a old).mono keep
  · obtain ⟨rfl,_⟩ := (spec a (num 0)).mp new
    exact row.mono keep

theorem base (family : Family bound c) : Hull bound c :=
  record (empty bound) (.inl family)

theorem negate (child : Hull bound c) : Hull bound (negCode c) := by
  obtain ⟨t,hit,closed⟩ := child
  exact record closed (.inr (.inl ⟨c,rfl,hit⟩))

theorem imply (left : Hull bound a) (right : Hull bound b) : Hull bound (atom 3 a b) := by
  obtain ⟨t,ha,ct⟩ := left
  obtain ⟨u,hb,cu⟩ := right
  obtain ⟨v,join⟩ := Join.combine t u
  have keepT : ∀ c, mark t c (num 0) → mark v c (num 0) :=
    fun c hit => (join c (num 0)).mpr (.inl hit)
  have keepU : ∀ c, mark u c (num 0) → mark v c (num 0) :=
    fun c hit => (join c (num 0)).mpr (.inr hit)
  have closed : Closed bound v := by
    intro c hit
    exact ((join c (num 0)).mp hit).elim
      (fun h => (ct c h).mono keepT) (fun h => (cu c h).mono keepU)
  exact record closed (.inr (.inr ⟨a,b,rfl,keepT a ha,keepU b hb⟩))

theorem negative (member : Hull bound (negCode a)) : Hull bound a := by
  obtain ⟨t,hit,closed⟩ := member
  rcases closed _ hit with family | ⟨b,eq,child⟩ | ⟨b,c,eq,_,_⟩
  · exact base family.negative
  · have same : a = b := (pair_inj (pair_inj eq).2).1
    subst b
    exact ⟨t,child,closed⟩
  · have bad : (2 : Nat) = 3 := num_inj.mp (pair_inj eq).1
    omega

theorem implication (member : Hull bound (atom 3 a b)) :
    Hull bound a ∧ Hull bound b := by
  obtain ⟨t,hit,closed⟩ := member
  rcases closed _ hit with family | ⟨c,eq,_⟩ | ⟨c,d,eq,left,right⟩
  · exact ⟨base family.implication.1,base family.implication.2⟩
  · have bad : (3 : Nat) = 2 := num_inj.mp (pair_inj eq).1
    omega
  · have first : a = c := (pair_inj (pair_inj eq).2).1
    have second : b = d := (pair_inj (pair_inj (pair_inj eq).2).2).1
    subst c d
    exact ⟨⟨t,left,closed⟩,⟨t,right,closed⟩⟩

theorem leafFamily (member : Hull bound c) (leaf : Free.Leaf c) : Family bound c := by
  obtain ⟨t,hit,closed⟩ := member
  rcases closed _ hit with family | ⟨a,eq,_⟩ | ⟨a,b,eq,_,_⟩
  · exact family
  · exact (leaf.notNeg eq).elim
  · exact (leaf.notImp eq).elim

/-- The visit certificate is an internal formation proof, including
for nonstandard roots. It cannot manufacture an ill-formed root. -/
theorem formed (member : Hull bound c) : LTF.LA2.Checker.WF c := by
  obtain ⟨t,hit,closed⟩ := member
  let R := fun q => mark t q (num 0) → LTF.LA2.Checker.WF q
  have dp : Definable R := by
    unfold Definable R
    exact dp_imp (dp_mark (dt_const t) (dt_var 0) (dt_const (num 0)))
      (app₁ NormImages.wfDefined (dt_var 0))
  have built : R c := by
    apply strong_induction_on c dp
    intro q ih present
    rcases closed q present with family | ⟨a,eq,child⟩ | ⟨a,b,eq,left,right⟩
    · exact family.1
    · subst q
      exact RawTree.wfNegIntro (ih a (Choice.negSmall a) child)
    · subst q
      exact RawTree.wfImpIntro (ih a (Choice.leftSmall 3 a b) left)
        (ih b (Choice.rightSmall 3 a b) right)
  exact built hit

theorem mono {larger : M} (member : Hull bound c) (room : le bound larger) :
    Hull larger c := by
  obtain ⟨t,hit,closed⟩ := member
  refine ⟨t,hit,?_⟩
  intro q present
  rcases closed q present with family | neg | imp
  · exact .inl (family.mono room)
  · exact .inr (.inl neg)
  · exact .inr (.inr imp)

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

/-- Whole-formula degree need not be below the boundary. Only the
Boolean leaves read by the formula need to survive the slice. -/
theorem forces (source : Stable.Live D W p s)
    (left : Slice p bound u) (right : Slice s bound v)
    (member : Hull bound c) (forced : Free.Forces p s c e P) :
    Free.Forces u v c e P := by
  intro t table
  obtain ⟨z,full,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d)
    identityDefined (defined bound) identityMap
    (fun _ h => negative h) (fun _ _ h => implication h)
    (fun _ hit => source.leaf hit)
    (fun _ _ pos neg => source.separate pos neg)
    (fun _ _ low _ eq => eq ▸ low) table.1
    (fun q d small chosen leaf eq => by
      subst d
      have family := leafFamily chosen leaf
      exact ⟨fun hit => (table.2 q small).1 (left.keeps family hit),
        fun hit => (table.2 q small).2 (right.keeps family hit)⟩)
  exact (reads c c (lt_succ_self c) member rfl).symm.trans (forced z full)

theorem prepare (source : Stable.Live D W p s) (bound : M) :
    ∃ u v, Slice p bound u ∧ Slice s bound v ∧
      RankPersistent.RankedLive D W bound u v ∧
      ∀ c e (P : Prop), Hull bound c →
        Free.Forces p s c e P → Free.Forces u v c e P := by
  obtain ⟨u,left⟩ := RankSlice.clip p bound
  obtain ⟨v,right⟩ := RankSlice.clip s bound
  exact ⟨u,v,left,right,RankPersistent.persistent source left right,
    fun _ _ _ member forced => forces source left right member forced⟩

#print axioms negate
#print axioms imply
#print axioms leafFamily
#print axioms formed
#print axioms forces
#print axioms prepare
end LTF.RULES.RankBoolean
