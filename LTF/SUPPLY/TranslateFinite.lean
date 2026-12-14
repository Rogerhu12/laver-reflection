import LTF.H6.FreeReadback
import LTF.H6.FreeIntro

/-!
# Finite Boolean combinations with internal leaf labels

The syntax here is only the fixed connective pattern of a compiler
instruction. Its leaves are arbitrary elements of the PA model.
The induction over the translated source code remains internal.
-/
namespace LTF.SUPPLY.TranslateFinite
open LTF.A.Model LTF.H6
open LTF.H6.Free
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode chart)
open LTF.H6.Tower (names selector)

variable {M : Type} [Ops M] [IsPA M]
variable {e p q r a b c : M} {P Q R : Prop}

inductive Tree (M : Type) where
  | leaf (c : M)
  | neg (a : Tree M)
  | imp (a b : Tree M)

def Tree.code : Tree M → M
  | .leaf c => c
  | .neg a => negCode a.code
  | .imp a b => atom 3 a.code b.code

def Tree.truth (V : M → Prop) : Tree M → Prop
  | .leaf c => V c
  | .neg a => ¬ a.truth V
  | .imp a b => a.truth V → b.truth V

def Tree.leaves : Tree M → List M
  | .leaf c => [c]
  | .neg a => a.leaves
  | .imp a b => a.leaves ++ b.leaves

def Reflection (c e : M) (P : Prop) :=
  (Positive (names (num 0)) (chart selector) c e → P) ∧
  (Negative (names (num 0)) (chart selector) c e → ¬ P)

theorem Reflection.congr (h : Reflection c e P) (same : P ↔ Q) : Reflection c e Q :=
  ⟨fun yes => same.mp (h.1 yes),fun no truth => h.2 no (same.mpr truth)⟩

private theorem evaluate (t : Tree M) (V : M → Prop) {n u v w : M}
    (compatible : Compatible u v n e w) (small : lt t.code n)
    (read : ∀ a ∈ t.leaves, lt a n → (bit w a ↔ V a)) :
    bit w t.code ↔ t.truth V := by
  induction t with
  | leaf c => exact read c (List.mem_singleton.mpr rfl) small
  | neg t ih =>
    rw [Tree.code,compatible.neg small,Tree.truth]
    exact not_congr (ih (lt_trans (Choice.negSmall _) small) read)
  | imp t s ih jh =>
    rw [Tree.code,compatible.imp small,Tree.truth]
    exact imp_congr
      (ih (lt_trans (Choice.leftSmall ..) small)
        (fun a ha => read a (List.mem_append.mpr (.inl ha))))
      (jh (lt_trans (Choice.rightSmall ..) small)
        (fun a ha => read a (List.mem_append.mpr (.inr ha))))

private theorem insert (e s : M) (l : List M) (V : M → Prop) :
    ∃ u, ∀ c, mark u c e ↔ mark s c e ∨ c ∈ l ∧ V c := by
  induction l with
  | nil => exact ⟨s,fun c => by simp⟩
  | cons a l ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases yes : V a
    · obtain ⟨j,hj⟩ := Diagonal.singleton a e
      obtain ⟨u,hu⟩ := Join.combine v j
      refine ⟨u,fun c => ?_⟩
      rw [hu,hv,hj,List.mem_cons]
      constructor
      · rintro ((old|⟨member,truth⟩)|⟨rfl,_⟩)
        · exact .inl old
        · exact .inr ⟨.inr member,truth⟩
        · exact .inr ⟨.inl rfl,yes⟩
      · rintro (old|⟨rfl|member,truth⟩)
        · exact .inl (.inl old)
        · exact .inr ⟨rfl,rfl⟩
        · exact .inl (.inr ⟨member,truth⟩)
    · refine ⟨v,fun c => ?_⟩
      rw [hv,List.mem_cons]
      constructor
      · rintro (old|⟨member,truth⟩)
        · exact .inl old
        · exact .inr ⟨.inr member,truth⟩
      · rintro (old|⟨rfl|member,truth⟩)
        · exact .inl old
        · exact (yes truth).elim
        · exact .inr ⟨member,truth⟩

private theorem realize (t : Tree M) (V : M → Prop) {u v k : M}
    (mask : Mask (names (num 0)) (chart selector) k u v)
    (leaves : ∀ a ∈ t.leaves, Leaf a)
    (agree : ∀ a ∈ t.leaves, Asserts u v a e (V a)) :
    ∃ w, Compatible u v (S t.code) e w ∧ (bit w t.code ↔ t.truth V) := by
  obtain ⟨s,hs⟩ := insert e u t.leaves V
  obtain ⟨r,hr⟩ := insert e v t.leaves (fun a => ¬ V a)
  have leaf (a) (hit : mark s a e ∨ mark r a e) : Leaf a := by
    rw [hs,hr] at hit
    rcases hit with (old|⟨member,_⟩)|(old|⟨member,_⟩)
    · exact mask.leaf a e (.inl old)
    · exact leaves a member
    · exact mask.leaf a e (.inr old)
    · exact leaves a member
  have separate (a) (_ : lt a (S t.code)) (yes : mark s a e) (no : mark r a e) : False := by
    rw [hs] at yes
    rw [hr] at no
    rcases yes with old|⟨member,truth⟩
    · rcases no with negative|⟨member,falsehood⟩
      · exact coherent mask mask a e old negative
      · exact falsehood ((agree a member).1 old)
    · rcases no with negative|⟨_,falsehood⟩
      · exact (agree a member).2 negative truth
      · exact falsehood truth
  obtain ⟨w,complete⟩ := completeCut s r (S t.code) e leaf separate
  have original : Compatible u v (S t.code) e w :=
    ⟨complete.1,fun a ha => ⟨
      fun positive => (complete.2 a ha).1 ((hs a).mpr (.inl positive)),
      fun negative => (complete.2 a ha).2 ((hr a).mpr (.inl negative))⟩⟩
  refine ⟨w,original,evaluate t V original (lt_succ_self _) ?_⟩
  intro a member ha
  by_cases truth : V a
  · exact iff_of_true ((complete.2 a ha).1 ((hs a).mpr (.inr ⟨member,truth⟩))) truth
  · exact iff_of_false ((complete.2 a ha).2 ((hr a).mpr (.inr ⟨member,truth⟩))) truth

private theorem stable (t : Tree M) (V : M → Prop)
    (sound : ∀ a ∈ t.leaves, Reflection a e (V a)) :
    ∃ k, ∀ u v, Mask (names (num 0)) (chart selector) k u v →
      ∀ a ∈ t.leaves, Asserts u v a e (V a) := by
  induction t with
  | leaf c =>
    have s := sound c (List.mem_singleton.mpr rfl)
    by_cases truth : V c
    · have fail : ¬ Negative (names (num 0)) (chart selector) c e := fun h => s.2 h truth
      obtain ⟨k,missing⟩ := Classical.not_forall.mp fail
      refine ⟨k,fun u v mask a ha => ?_⟩
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨fun _ => truth,fun hit _ => missing ⟨u,v,mask,byNegative hit⟩⟩
    · have fail : ¬ Positive (names (num 0)) (chart selector) c e := fun h => truth (s.1 h)
      obtain ⟨k,missing⟩ := Classical.not_forall.mp fail
      refine ⟨k,fun u v mask a ha => ?_⟩
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨fun hit => (missing ⟨u,v,mask,byPositive hit⟩).elim,fun _ => truth⟩
  | neg t ih => exact ih sound
  | imp t s ih jh =>
    obtain ⟨i,left⟩ := ih (fun a ha => sound a (List.mem_append.mpr (.inl ha)))
    obtain ⟨j,right⟩ := jh (fun a ha => sound a (List.mem_append.mpr (.inr ha)))
    refine ⟨add i j,fun u v mask a ha => ?_⟩
    rcases List.mem_append.mp ha with before|after
    · exact left u v (weakenBound mask (le_add_right _ _)) a before
    · exact right u v (weakenBound mask (le_add_left _ _)) a after

theorem reflect (t : Tree M) (V : M → Prop)
    (leaves : ∀ a ∈ t.leaves, Leaf a)
    (sound : ∀ a ∈ t.leaves, Reflection a e (V a)) :
    Reflection t.code e (t.truth V) := by
  obtain ⟨k,agree⟩ := stable t V sound
  constructor
  · intro yes
    obtain ⟨u,v,mask,force⟩ := yes k
    obtain ⟨w,complete,read⟩ := realize t V mask leaves (agree u v mask)
    exact read.mp ((force w complete).mpr trivial)
  · intro no truth
    obtain ⟨u,v,mask,force⟩ := no k
    obtain ⟨w,complete,read⟩ := realize t V mask leaves (agree u v mask)
    exact (force w complete).mp (read.mpr truth)

/-- The compiler's terms and its localized kernels are literals of
this form. A direct universal is deliberately not in the first case. -/
def Literal (p a : M) :=
  (p = a ∧ ∃ i j, a = atom 0 i j ∨ a = atom 1 i j) ∨
  (p = negCode a ∧ ∃ i y, a = atom 4 i y)

theorem Literal.leaf (h : Literal p a) : Leaf a := by
  rcases h with ⟨_,i,j,eq|eq⟩|⟨_,i,y,eq⟩
  · exact ⟨i,j,.inl eq⟩
  · exact ⟨i,j,.inr (.inl eq)⟩
  · exact ⟨i,y,.inr (.inr eq)⟩

theorem Literal.codeEq (h : Literal p a) (k : Literal q a) : p = q := by
  rcases h with ⟨hp,i,j,eq|eq⟩|⟨hp,i,j,eq⟩ <;>
    rcases k with ⟨hq,l,m,other|other⟩|⟨hq,l,m,other⟩
  all_goals first
    | exact hp.trans hq.symm
    | have clash := num_inj.mp (pair_inj (eq.symm.trans other)).1
      omega

private structure Piece (p e a : M) (P : Prop) where
  tree : Tree M
  code : tree.code = p
  support : tree.leaves = [a]
  leaf : Leaf a
  value : Prop
  sound : Reflection a e value
  truth : ∀ V, (V a ↔ value) → (tree.truth V ↔ P)

private noncomputable def piece (lit : Literal p a) (sound : Reflection p e P) :
    Piece p e a P := by
  classical
  by_cases eq : p = a
  · refine ⟨.leaf a,eq.symm,rfl,lit.leaf,P,?_,fun V hv => hv⟩
    simpa only [eq] using sound
  · have ne : p = negCode a := (lit.resolve_left (fun h => eq h.1)).1
    refine ⟨.neg (.leaf a),ne.symm,rfl,lit.leaf,¬ P,?_,?_⟩
    · constructor
      · intro yes
        have denied := Free.Intro.deny yes
        rw [← ne] at denied
        exact sound.2 denied
      · intro no falsehood
        have positive := Free.Intro.negate no
        rw [← ne] at positive
        exact falsehood (sound.1 positive)
    · intro V hv
      change (¬ V a) ↔ P
      rw [hv]
      exact ⟨Classical.byContradiction,fun truth no => no truth⟩

private theorem conjunction (P Q : Prop) : (¬ (P → ¬ Q)) ↔ P ∧ Q := by
  classical
  simp

theorem twoConj (lp : Literal p a) (lq : Literal q b) (different : a ≠ b)
    (sp : Reflection p e P) (sq : Reflection q e Q) :
    Reflection (BoolSigns.conjCode p q) e (P ∧ Q) := by
  classical
  let A := piece lp sp
  let B := piece lq sq
  let V := fun x => if x = a then A.value else B.value
  have va : V a ↔ A.value := by simp only [V,if_pos rfl,ite_true,ite_false]
  have vb : V b ↔ B.value := by simp only [V,if_neg (Ne.symm different),ite_true,ite_false]
  let t := Tree.neg (Tree.imp A.tree (Tree.neg B.tree))
  have support : t.leaves = [a,b] := by simp only [t,Tree.leaves,A.support,B.support,List.singleton_append]
  have leaves : ∀ x ∈ t.leaves, Leaf x := by
    intro x hx
    rw [support,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact A.leaf
    · exact B.leaf
  have sound : ∀ x ∈ t.leaves, Reflection x e (V x) := by
    intro x hx
    rw [support,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact A.sound.congr va.symm
    · exact B.sound.congr vb.symm
  have read := reflect t V leaves sound
  have truth : t.truth V ↔ P ∧ Q := by
    change (¬ (A.tree.truth V → ¬ B.tree.truth V)) ↔ _
    rw [A.truth V va,B.truth V vb]
    exact conjunction P Q
  have code : t.code = BoolSigns.conjCode p q := by
    simp only [t,Tree.code,A.code,B.code]
    rfl
  rw [← code]
  exact read.congr truth

theorem twoConjDirect (lp : Literal p a) (lb : Leaf b) (different : a ≠ b)
    (sp : Reflection p e P) (sb : Reflection b e Q) :
    Reflection (BoolSigns.conjCode p b) e (P ∧ Q) := by
  classical
  let A := piece lp sp
  let B : Piece b e b Q := ⟨.leaf b,rfl,rfl,lb,Q,sb,fun _ same => same⟩
  let V := fun x => if x = a then A.value else B.value
  have va : V a ↔ A.value := by simp only [V,if_pos rfl,ite_true,ite_false]
  have vb : V b ↔ B.value := by simp only [V,if_neg (Ne.symm different),ite_true,ite_false]
  let t := Tree.neg (Tree.imp A.tree (Tree.neg B.tree))
  have support : t.leaves = [a,b] := by simp only [t,Tree.leaves,A.support,B.support,List.singleton_append]
  have leaves : ∀ x ∈ t.leaves, Leaf x := by
    intro x hx
    rw [support,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact A.leaf
    · exact B.leaf
  have sound : ∀ x ∈ t.leaves, Reflection x e (V x) := by
    intro x hx
    rw [support,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact A.sound.congr va.symm
    · exact B.sound.congr vb.symm
  have read := reflect t V leaves sound
  have truth : t.truth V ↔ P ∧ Q := by
    change (¬ (A.tree.truth V → ¬ B.tree.truth V)) ↔ _
    rw [A.truth V va,B.truth V vb]
    exact conjunction P Q
  have code : t.code = BoolSigns.conjCode p b := by
    simp only [t,Tree.code,A.code,B.code]
    rfl
  rw [← code]
  exact read.congr truth

theorem threeConj (lp : Literal p a) (lq : Literal q b) (lr : Literal r c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sp : Reflection p e P) (sq : Reflection q e Q) (sr : Reflection r e R) :
    Reflection (BoolSigns.conjCode p (BoolSigns.conjCode q r)) e (P ∧ Q ∧ R) := by
  classical
  let A := piece lp sp
  let B := piece lq sq
  let C := piece lr sr
  let V := fun x => if x = a then A.value else if x = b then B.value else C.value
  have va : V a ↔ A.value := by simp only [V,if_pos rfl,ite_true,ite_false]
  have vb : V b ↔ B.value := by simp only [V,if_neg (Ne.symm ab),if_pos rfl,ite_true,ite_false]
  have vc : V c ↔ C.value := by simp only [V,if_neg (Ne.symm ac),if_neg (Ne.symm bc),ite_true,ite_false]
  let t := Tree.neg (Tree.imp A.tree
    (Tree.neg (Tree.neg (Tree.imp B.tree (Tree.neg C.tree)))))
  have support : t.leaves = [a,b,c] := by
    simp only [t,Tree.leaves,A.support,B.support,C.support,List.singleton_append]
  have leaves : ∀ x ∈ t.leaves, Leaf x := by
    intro x hx
    rw [support,List.mem_cons,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact A.leaf
    · exact B.leaf
    · exact C.leaf
  have sound : ∀ x ∈ t.leaves, Reflection x e (V x) := by
    intro x hx
    rw [support,List.mem_cons,List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact A.sound.congr va.symm
    · exact B.sound.congr vb.symm
    · exact C.sound.congr vc.symm
  have read := reflect t V leaves sound
  have truth : t.truth V ↔ P ∧ Q ∧ R := by
    change (¬ (A.tree.truth V → ¬ (¬ (B.tree.truth V → ¬ C.tree.truth V)))) ↔ _
    rw [A.truth V va,B.truth V vb,C.truth V vc]
    rw [conjunction Q R,conjunction P (Q ∧ R)]
  have code : t.code = BoolSigns.conjCode p (BoolSigns.conjCode q r) := by
    simp only [t,Tree.code,A.code,B.code,C.code]
    rfl
  rw [← code]
  exact read.congr truth

#print axioms reflect
#print axioms twoConj
#print axioms threeConj
end LTF.SUPPLY.TranslateFinite
