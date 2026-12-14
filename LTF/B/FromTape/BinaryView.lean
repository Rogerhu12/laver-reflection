import LTF.B.FromTape.BinaryCore

/-! The first operand is still independent of the second operand's
result slot after all the earlier openings. This property is carried
through the actual history, including for nonstandard depths. -/
namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
open Source (equal negS impS allS andS exS)
open Translate (high loc opAt)
open Translate.Graph (binaryValue)
open Change (Result diff)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M] {d z j y f g p q x t i a b c r s u v w C : M}
variable {src : M → M → M → M → M} {dst : B.ArithGraph.Ternary}

theorem fixName (t : M) (e : x ≠ i) : Source.Change i t x x := .inr ⟨e,rfl⟩
theorem moveName (x t : M) : Source.Change x t x t := .inl ⟨rfl,rfl⟩

theorem movePlaced (dst : B.ArithGraph.Ternary) (out : Slots.Outside i)
    (p : Source.Change i t x u) (q : Source.Change i t y v) (r : Source.Change i t z w) :
    Result i t (placed dst x y z) (placed dst u v w) := by
  have same : Result i t (Slots.code dst) (Slots.code dst) := by
    apply Result.frozen (dst (j := 3) 0 1 2).body
    intro n hn
    by_cases e₀ : n = 0
    · subst n
      exact out.1
    by_cases e₁ : n = 1
    · subst n
      exact out.2.1
    by_cases e₂ : n = 2
    · subst n
      exact out.2.2
    rw [(dst (j := 3) 0 1 2).bounded n (by omega)] at hn
    contradiction
  exact Result.ex out.1 ((Result.eqF (fixName t out.1) p).conj
    (Result.ex out.2.1 ((Result.eqF (fixName t out.2.1) q).conj
      (Result.ex out.2.2 ((Result.eqF (fixName t out.2.2) r).conj same)))))

theorem formedPlaced (dst : B.ArithGraph.Ternary) (x y z : M) :
    Formed (placed dst x y z) :=
  Syntax.ex _ (Syntax.conj (Syntax.eqF _ _)
    (Syntax.ex _ (Syntax.conj (Syntax.eqF _ _)
      (Syntax.ex _ (Syntax.conj (Syntax.eqF _ _) (Syntax.code (dst (j := 3) 0 1 2).body))))))

def row (x y f g G : M) := exS x (exS y (andS f (andS g G)))

theorem formedRow (x y : M) (a : Formed f) (b : Formed g) (r : Formed c) :
    Formed (row x y f g c) :=
  Syntax.ex _ (Syntax.ex _ (Syntax.conj a (Syntax.conj b r)))

theorem sourceQuiet (law : Law src dst) (e : i ≠ z)
    (h : i ≠ S z → Stable i f) (k : i ≠ S (S z) → Stable i g) :
    Stable i (binaryValue src z f g) :=
  Stable.ex (x := S z) (fun a => Stable.ex (x := S (S z)) (fun b =>
    (h a.symm).conj ((k b.symm).conj (law.quiet a b e.symm))))

theorem targetQuiet (dst : B.ArithGraph.Ternary) (e : i ≠ y)
    (h : i ≠ j → Stable (high i) p) (k : i ≠ S j → Stable (high i) q) :
    Stable (high i) (opAt dst j (high y) p q) := by
  have ne {x : M} (a : high x ≠ high i) : i ≠ x := fun h => a (congrArg high h.symm)
  refine Stable.ex (x := high j) (fun a => Stable.ex (x := high (S j)) (fun b =>
    (h (ne a)).conj ((k (ne b)).conj ?_)))
  exact fun t => movePlaced dst (Slots.outside i)
    (fixName t a) (fixName t b) (fixName t (highNe e.symm))

theorem exSmall (h : lt (exS x a) t) : lt x t ∧ lt a t := by
  have k : lt (allS x (negS a)) t := lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  have l : lt (negS a) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) k
  exact ⟨lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) k,
    lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) l⟩

private theorem mapRow (nx : x ≠ i) (ny : y ≠ i) (keep : Result i t c c)
    (h : Shift i t (row x y f g c) u) :
    ∃ a b, u = row x y a b c ∧ Shift i t f a ∧ Shift i t g b := by
  obtain ⟨_,rfl,outer⟩ := Change.pullEx (i := x)
    (a := exS y (andS f (andS g c))) nx h
  obtain ⟨_,rfl,inner⟩ := Change.pullEx (i := y)
    (a := andS f (andS g c)) ny outer
  obtain ⟨a,_,rfl,ha,rest⟩ := Change.pullConj (a := f) (c := andS g c) inner
  obtain ⟨b,r,rfl,hb,hr⟩ := Change.pullConj (a := g) (c := c) rest
  have e := keep r hr
  subst r
  exact ⟨a,b,rfl,ha,hb⟩

theorem project (law : Law src dst) (room : Paired.Room d z j y)
    (h : TermScope d (S z) j f p)
    (run : Run d (binaryValue src z f g) (opAt dst j (high y) p q) C s u) :
    ∃ a b m n, s = binaryValue src z a b ∧ u = opAt dst j (high y) m n ∧
      Run d f p C a m ∧ Run d g q C b n ∧ Stable (S (S z)) a ∧ Stable (high (S j)) m := by
  let P := fun i D s u => le i d → ∃ a b m n,
    s = binaryValue src z a b ∧ u = opAt dst j (high y) m n ∧
    Run i f p D a m ∧ Run i g q D b n ∧ Stable (S (S z)) a ∧ Stable (high (S j)) m
  have dp : Definable₄ P := by
    have df := run_def f p
    have dg := run_def g q
    have ds := stable_def (S (S z))
    have dt := stable_def (high (S j))
    unfold Definable₄ P le binaryValue opAt exS andS allS impS negS H.pack
    simp only [List.foldr]
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply app₄ df
      | apply app₄ dg
      | apply app₁ ds
      | apply app₁ dt
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_ex
  have nz : ¬ lt (S (S z)) d := fun e =>
    room.1 (lt_trans (lt_succ_self _) (lt_trans (lt_succ_self _) e))
  have nj : ¬ lt (S j) d := fun e =>
    room.2.1 (lt_trans room.2.2 (lt_trans (lt_succ_self _) e))
  suffices result : P d C s u from result (le_refl _)
  refine run.fold dp (fun _ => ⟨f,g,p,q,rfl,rfl,Run.start _ _,Run.start _ _,
    fun t => h.2.2.1 _ t nz (diff (lt_succ_self _)).symm,
    fun t => h.2.2.2 _ t nj (diff (lt_succ_self _)).symm⟩) ?_
  intro i D s u t k r w prev fc small lo bound hs hu below
  have hi := lt_of_lt_of_le (lt_succ_self i) below
  have iz := lt_of_lt_of_le hi (le_of_not_lt room.1)
  have iy := lt_of_lt_of_le hi (le_of_not_lt room.2.1)
  have ij := lt_trans iy room.2.2
  have x₁ := (diff (lt_trans iz (lt_succ_self _))).symm
  have x₂ := (diff (lt_trans iz (lt_trans (lt_succ_self _) (lt_succ_self _)))).symm
  have y₁ := (highNe (diff ij)).symm
  have y₂ := (highNe (diff (lt_trans ij (lt_succ_self _)))).symm
  obtain ⟨a,b,m,n,rfl,rfl,left,right,sa,sm⟩ := prev (.inl hi)
  have low : lt (S (S z)) t := (exSmall (exSmall (x := S z) hs.view.1).2).1
  have top : lt (high (S j)) t := (exSmall (exSmall (x := high j) hu.view.1).2).1
  have keep := law.quiet (a := S (S (S z))) x₁ x₂ (diff iz).symm t
  have stay := movePlaced dst (Slots.outside i)
    (fixName t y₁) (fixName t y₂) (fixName t (highNe (diff iy).symm))
  obtain ⟨a',b',rfl,ha,hb⟩ := mapRow x₁ x₂ keep hs
  obtain ⟨m',n',rfl,hm,hn⟩ := mapRow y₁ y₂ stay hu
  exact ⟨a',b',m',n',rfl,rfl,left.extend fc small lo bound ha hm,
    right.extend fc small lo bound hb hn,sa.after (diff low) ha,sm.after (diff top) hm⟩

#check project
#print axioms project
end LTF.B.FromTape.Witness.Walk.Binary
