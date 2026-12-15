import LTF.H6.Bounded
import LTF.H6.Foundation

/-! In the original bottom domain, every nonempty object except
the first limit has a terminal element below the object's own code. -/
namespace LTF.TOP3.Sep
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord domain mem)
variable {M : Type} [Ops M] [IsPA M] {x y a i j k : M}

def Last (a x : M) := mem x a ∧ ∀ z, mem z a → ¬ mem x z

private theorem greatest {P : M → Prop} (d : Definable P)
    (low : ∀ x, P x → lt x a) (someP : ∃ x, P x) :
    ∃ x, P x ∧ ∀ z, P z → ¬ lt x z := by
  have f : Definable (fun u => ∀ x, P x → lt x u) := by
    unfold Definable
    apply dp_all
    exact dp_imp (app₁ d (dt_var 0)) (dp_lt (dt_var 0) (dt_var 1))
  obtain ⟨m,bound,minimal⟩ := Names.least f a low
  rcases zero_or_succ m with rfl|⟨n,rfl⟩
  · obtain ⟨x,h⟩ := someP
    exact (not_lt_zero x (bound _ h)).elim
  refine ⟨n,?_,fun z h => not_lt_of_le (lt_succ.mp (bound z h))⟩
  apply Classical.byContradiction
  intro absent
  exact minimal _ (lt_succ_self _) fun z h =>
    (lt_succ.mp (bound z h)).resolve_right (fun eq => absent (eq ▸ h))

private theorem order (i : M) (h : lt j k) : lt (ord i j) (ord i k) :=
  mul_lt_mul_of_pos_left (succ_lt_succ (mul_lt_mul_of_pos_left h zero_lt_two))
    (two_pow_pos _)

private def Large (x : M) := ¬ ∃ i, x = ord (num 0) i

private theorem classifies (a : domain y (num 0)) :
    FiniteGraph.FiniteName y ∨ ∃ k, y = ord (num 1) k := by
  rcases Names.inspect a with ⟨j,k,e,p⟩|⟨_,_,p⟩|⟨s,e,_,_⟩|⟨_,_,p⟩
  · rcases lt_succ.mp p with d|d
    · have q : j = num 0 := (lt_succ.mp d).resolve_left (not_lt_zero _)
      exact .inl (.inl ⟨k,by rw [q] at e; exact e⟩)
    · rw [d,← numeral 0] at e
      exact .inr ⟨k,e⟩
  · exact (not_lt_zero _ p).elim
  · exact .inl (.inr ⟨s,e⟩)
  · exact (not_lt_zero _ p).elim

private theorem climb (b : Large x) (dy : domain y (num 0)) (m : mem x y) :
    Large y ∧ lt x y := by
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨u,v,rfl,cmp⟩ := Names.mem_ord.mp m
    have e := (Or.resolve_left cmp (not_lt_zero _)).1
    exact b ⟨v,by rw [e]⟩
  rcases classifies dy with f|⟨k,rfl⟩
  · exact Separator.member_lt dy f m
  obtain ⟨u,v,rfl,cmp⟩ := Names.mem_ord.mp m
  rcases cmp with low|⟨rfl,p⟩
  · rw [numeral 0] at low
    have e := (lt_succ.mp low).resolve_left (not_lt_zero _)
    exact (b ⟨v,by rw [e]⟩).elim
  · exact order _ p

private theorem finiteLast (da : domain a (num 0)) (fa : FiniteGraph.FiniteName a)
    (ne : ∃ x, mem x a) : ∃ x, Last a x ∧ lt x a := by
  have sm (x : M) (h : mem x a) : lt x a := Separator.member_lt da fa h
  have d : Definable (fun x => mem x a) :=
    app₂ FiniteGraph.memDef (dt_var 0) (dt_const a)
  by_cases big : ∃ x, mem x a ∧ Large x
  · have k : Definable (fun x => mem x a ∧ Large x) := by
      unfold Definable
      apply dp_and d
      unfold Large ord pair S
      definable
    obtain ⟨x,⟨h,b⟩,last⟩ := greatest k (fun x p => sm x p.1) big
    refine ⟨x,⟨h,?_⟩,sm x h⟩
    intro y m r
    have step := climb b (Names.initial da m) r
    exact last y ⟨m,step.1⟩ step.2
  obtain ⟨x,h,last⟩ := greatest d sm ne
  refine ⟨x,⟨h,?_⟩,sm x h⟩
  intro y m r
  have f : ∃ k, y = ord (num 0) k := Classical.byContradiction fun bad => big ⟨y,m,bad⟩
  exact last y m (Separator.member_lt (Names.initial da m) (.inl f) r)

theorem endpoint (da : domain a (num 0)) (ne : ∃ x, mem x a) :
    a = ord (num 1) (num 0) ∨ ∃ x, Last a x ∧ lt x a := by
  rcases classifies da with f|⟨k,rfl⟩
  · exact .inr (finiteLast da f ne)
  rcases zero_or_succ k with rfl|⟨j,rfl⟩
  · exact .inl rfl
  right
  refine ⟨ord (num 1) j,⟨Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩),?_⟩,
    order _ (lt_succ_self _)⟩
  intro z m e
  obtain ⟨u,v,rfl,l⟩ := Names.mem_ord.mp m
  have n := Names.comparable.mp e
  rcases l with lo|⟨rfl,p⟩
  · rcases n with r|⟨rfl,_⟩
    · exact lt_asymm lo r
    · exact lt_irrefl _ lo
  · exact not_lt_of_le (lt_succ.mp p) (Or.resolve_left n (lt_irrefl _)).2

#print axioms endpoint
end LTF.TOP3.Sep
