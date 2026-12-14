import LTF.H6.Readback
import LTF.H6.FreeInversion
import LTF.H6.FreeAtoms

/-! Soundness on fixed set formulas. A forced implication need not
have a forced disjunct. Instead we build one compatible truth table
agreeing with the actual values of all its Boolean leaves. -/
namespace LTF.H6.Free.Sound
open LTF.A.Model
open Readback (binary unary Matches update)
open Tower (selector names)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M] {h e p s t n b : M}

def leaves : B.Fm → List B.Fm
  | .neg a => leaves a
  | .imp a d => leaves a ++ leaves d
  | a => [a]

theorem leafCode (a q : B.Fm) (u : q ∈ leaves a) : Leaf (num q.code : M) := by
  induction a with
  | eq i j =>
    simp only [leaves,List.mem_singleton] at u
    rw [u,B.Fm.code,binary]
    exact ⟨_,_,.inl rfl⟩
  | mem i j =>
    simp only [leaves,List.mem_singleton] at u
    rw [u,B.Fm.code,binary]
    exact ⟨_,_,.inr (.inl rfl)⟩
  | neg a ih => exact ih u
  | imp a d ih jh => exact (List.mem_append.mp u).elim ih jh
  | all i a =>
    simp only [leaves,List.mem_singleton] at u
    rw [u,B.Fm.code,binary]
    exact ⟨_,_,.inr (.inr rfl)⟩

theorem evaluate (a : B.Fm) (θ : Nat → Obj h) (ok : Compatible p s n e t)
    (ltc : lt (num a.code) n)
    (given : ∀ q ∈ leaves a, lt (num q.code) n → (bit t (num q.code) ↔ B.Fm.Holds rel θ q)) :
    bit t (num a.code) ↔ B.Fm.Holds rel θ a := by
  induction a with
  | eq i j => exact given _ (List.mem_singleton.mpr rfl) ltc
  | mem i j => exact given _ (List.mem_singleton.mpr rfl) ltc
  | all i a => exact given _ (List.mem_singleton.mpr rfl) ltc
  | neg a ih =>
    rw [B.Fm.code,unary] at ltc ⊢
    rw [ok.neg ltc,B.Fm.Holds]
    exact not_congr (ih (lt_trans (Choice.negSmall _) ltc) given)
  | imp a d ih jh =>
    rw [B.Fm.code,binary] at ltc ⊢
    rw [ok.imp ltc,B.Fm.Holds]
    exact imp_congr
      (ih (lt_trans (Choice.leftSmall ..) ltc)
        (fun q u => given q (List.mem_append.mpr (.inl u))))
      (jh (lt_trans (Choice.rightSmall ..) ltc)
        (fun q u => given q (List.mem_append.mpr (.inr u))))

theorem insertAll (e s : M) (l : List B.Fm) (P : B.Fm → Prop) :
    ∃ u, ∀ c, mark u c e ↔ mark s c e ∨ ∃ q ∈ l, c = num q.code ∧ P q := by
  induction l with
  | nil => exact ⟨s,fun c => by simp⟩
  | cons q l ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases g : P q
    · obtain ⟨j,hj⟩ := Diagonal.singleton (num q.code) e
      obtain ⟨u,hu⟩ := Join.combine v j
      refine ⟨u,fun c => ?_⟩
      rw [hu,hv,hj]
      constructor
      · rintro ((a|⟨r,m,d,f⟩)|⟨a,_⟩)
        · exact .inl a
        · exact .inr ⟨r,.tail _ m,d,f⟩
        · exact .inr ⟨q,.head _,a,g⟩
      · rintro (a|⟨r,m,d,f⟩)
        · exact .inl (.inl a)
        rcases List.mem_cons.mp m with rfl|m
        · exact .inr ⟨d,rfl⟩
        · exact .inl (.inr ⟨r,m,d,f⟩)
    · refine ⟨v,fun c => ?_⟩
      rw [hv]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨r,m,d,f⟩
        exact ⟨r,.tail _ m,d,f⟩
      · rintro ⟨r,m,d,f⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact (g f).elim
        · exact ⟨r,m,d,f⟩

def Agrees (p s e : M) (θ : Nat → Obj h) (q : B.Fm) :=
  Asserts p s (num q.code) e (B.Fm.Holds rel θ q)

theorem realize (a : B.Fm) (θ : Nat → Obj h)
    (m : Mask (names h) (chart selector) b p s)
    (d : ∀ q ∈ leaves a, Agrees p s e θ q) :
    ∃ t, Compatible p s (S (num a.code)) e t ∧ (bit t (num a.code) ↔ B.Fm.Holds rel θ a) := by
  obtain ⟨u,hu⟩ := insertAll e p (leaves a) (B.Fm.Holds rel θ)
  obtain ⟨v,hv⟩ := insertAll e s (leaves a) (fun q => ¬ B.Fm.Holds rel θ q)
  have l (i) (z : mark u i e ∨ mark v i e) : Leaf i := by
    rw [hu,hv] at z
    rcases z with (x|⟨q,f,rfl,_⟩)|(x|⟨q,f,rfl,_⟩)
    · exact m.leaf _ _ (.inl x)
    · exact leafCode _ _ f
    · exact m.leaf _ _ (.inr x)
    · exact leafCode _ _ f
  have sep (i) (_ : lt i (S (num a.code))) (j : mark u i e) (k : mark v i e) : False := by
    rw [hu] at j
    rw [hv] at k
    rcases j with pos|⟨q,f,rfl,g⟩
    · rcases k with neg|⟨q,f,rfl,g⟩
      · exact coherent m m _ _ pos neg
      · exact g ((d q f).1 pos)
    · rcases k with neg|⟨z,_,eq,no⟩
      · exact (d q f).2 neg g
      obtain rfl := B.Fm.code_inj.mp (num_inj.mp eq)
      exact no g
  obtain ⟨t,k⟩ := completeCut u v (S (num a.code)) e l sep
  have old : Compatible p s (S (num a.code)) e t :=
    ⟨k.1,fun i hi => ⟨fun z => (k.2 i hi).1 ((hu i).mpr (.inl z)),
      fun z => (k.2 i hi).2 ((hv i).mpr (.inl z))⟩⟩
  refine ⟨t,old,evaluate a θ old (lt_succ_self _) ?_⟩
  intro q f ltq
  have g := k.2 _ ltq
  by_cases yes : B.Fm.Holds rel θ q
  · exact iff_of_true (g.1 ((hu _).mpr (.inr ⟨q,f,rfl,yes⟩))) yes
  · exact iff_of_false (g.2 ((hv _).mpr (.inr ⟨q,f,rfl,yes⟩))) yes

def Reflects (a : B.Fm) (θ : Nat → Obj h) (e : M) :=
  (Positive (names h) (chart selector) (num a.code) e → B.Fm.Holds rel θ a) ∧
  (Negative (names h) (chart selector) (num a.code) e → ¬ B.Fm.Holds rel θ a)

def Stable (a : B.Fm) (θ : Nat → Obj h) (e : M) :=
  ∃ b, ∀ p s, Mask (names h) (chart selector) b p s →
    ∀ q ∈ leaves a, Agrees p s e θ q

theorem stableOne {a : B.Fm} {θ : Nat → Obj h}
    (one : leaves a = [a]) (f : Reflects a θ e) : Stable a θ e := by
  by_cases yes : B.Fm.Holds rel θ a
  · have fail : ¬ Negative (names h) (chart selector) (num a.code) e :=
      fun n => f.2 n yes
    obtain ⟨b,no⟩ := Classical.not_forall.mp fail
    refine ⟨b,fun p s m q hq => ?_⟩
    rw [one,List.mem_singleton] at hq
    subst q
    exact ⟨fun _ => yes,fun z _ => no ⟨p,s,m,byNegative z⟩⟩
  have fail : ¬ Positive (names h) (chart selector) (num a.code) e :=
    fun ok => yes (f.1 ok)
  obtain ⟨b,no⟩ := Classical.not_forall.mp fail
  refine ⟨b,fun p s m q hq => ?_⟩
  rw [one,List.mem_singleton] at hq
  subst q
  exact ⟨fun z => (no ⟨p,s,m,byPositive z⟩).elim,fun _ => yes⟩

theorem fromStable {a : B.Fm} {θ : Nat → Obj h}
    (z : Stable a θ e) : Reflects a θ e := by
  obtain ⟨b,ok⟩ := z
  constructor
  · intro h
    obtain ⟨p,s,m,q⟩ := h b
    obtain ⟨t,d,v⟩ := realize a θ m (ok p s m)
    exact v.mp ((q t d).mpr trivial)
  · intro h yes
    obtain ⟨p,s,m,q⟩ := h b
    obtain ⟨t,d,v⟩ := realize a θ m (ok p s m)
    exact (q t d).mp (v.mpr yes)

theorem stabilize (a : B.Fm) {θ : Nat → Obj h} (l : Matches e θ) : Stable a θ e := by
  induction a generalizing θ e with
  | eq i j =>
    apply stableOne rfl
    unfold Reflects
    rw [B.Fm.code,binary,B.Fm.Holds]
    have f := equality (D := names h) (W := chart selector) (l i) (l j)
    exact ⟨fun yes => Subtype.ext (f.1.mp yes),fun no eq =>
      f.2.mp no (congrArg Subtype.val eq)⟩
  | mem i j =>
    apply stableOne rfl
    unfold Reflects
    rw [B.Fm.code,binary,B.Fm.Holds]
    have f := membership (D := names h) (W := chart selector) (l i) (l j)
    exact ⟨f.1.mp,f.2.mp⟩
  | neg a ih => exact ih l
  | imp a d ih jh =>
    obtain ⟨i,f⟩ := ih l
    obtain ⟨j,g⟩ := jh l
    refine ⟨add i j,fun p s k q hq => ?_⟩
    rcases List.mem_append.mp hq with r|r
    · exact f p s (weakenBound k (le_add_right _ _)) q r
    · exact g p s (weakenBound k (le_add_left _ _)) q r
  | all i a ih =>
    apply stableOne rfl
    unfold Reflects
    rw [B.Fm.code,binary,B.Fm.Holds]
    constructor
    · intro pos z
      obtain ⟨v,n⟩ := Choice.nextExists e (num i) z.val
      exact (fromStable (ih (update (z := z) l n))).1 (positiveInstance pos z.property n)
    · intro neg every
      obtain ⟨x,dx,_,v,n,p⟩ := selectorCounter neg
      let z : Obj h := ⟨x,dx⟩
      exact (fromStable (ih (update (z := z) l n))).2 p (every z)

theorem soundBoth (a : B.Fm) {θ : Nat → Obj h} (l : Matches e θ) :
    Reflects a θ e := fromStable (stabilize a l)

theorem interpret {j : Nat} (t : Laver.Arith.Term 8) (a : B.Fm)
    (ρ : Fin (8+j) → M) (f : Nat → Fin (8+j)) (θ : Nat → Obj h)
    (height : S (val (L1.Rows.env j ρ) t) = h)
    (labels : ∀ i, ρ (f i) = (θ i).val) (l : Matches e θ)
    (pos : Positive (names h) (chart selector) (num a.code) e) :
    sat ρ (L1.Top.interpret (adjacent t) j f a) :=
  (Semantics.interpret t a ρ f θ height labels).mpr ((soundBoth a l).1 pos)

#print axioms realize
#print axioms soundBoth
#print axioms interpret
end LTF.H6.Free.Sound
