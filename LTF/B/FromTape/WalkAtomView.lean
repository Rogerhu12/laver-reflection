import LTF.B.FromTape.WalkAtomScope

/-! Projection of the two operand histories of an atom. Each
earlier opening used a temporary above both result slots. Thus each
operand still ignores the other slot after projection. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal member negS impS allS andS exS)
open Translate (high atom atomAt)
open Fresh (Shift)
open Change (Result diff)
variable {M : Type} [Ops M] [IsPA M] {d f g p q C s u x y i t a b : M}
variable {R : M → M → M}

theorem changeRelation (rel : R = equal ∨ R = member)
    (h : Source.Change i t x a) (k : Source.Change i t y b) :
    Result i t (R x y) (R a b) := by
  rcases rel with rfl|rfl
  · exact Result.eqF h k
  · exact Result.mem h k

private theorem mapAtom (rel : R = equal ∨ R = member) (nx : x ≠ i) (ny : y ≠ i)
    (h : Shift i t (exS x (exS y (andS f (andS g (R x y))))) s) :
    ∃ a b, s = exS x (exS y (andS a (andS b (R x y)))) ∧ Shift i t f a ∧ Shift i t g b := by
  obtain ⟨_,rfl,outer⟩ := Change.pullEx (i := x)
    (a := exS y (andS f (andS g (R x y)))) nx h
  obtain ⟨_,rfl,inner⟩ := Change.pullEx (i := y)
    (a := andS f (andS g (R x y))) ny outer
  obtain ⟨a,_,rfl,ha,rest⟩ := Change.pullConj (a := f) (c := andS g (R x y)) inner
  obtain ⟨b,r,rfl,hb,hr⟩ := Change.pullConj (a := g) (c := (R x y)) rest
  have e := stableAtomRelation rel nx ny t r hr
  subst r
  exact ⟨a,b,rfl,ha,hb⟩

private theorem exLow (h : lt (exS x a) t) : lt x t ∧ lt a t := by
  have whole : lt (allS x (negS a)) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h
  have n : lt (negS a) t :=
    lt_trans (lt_trans (fst_lt_pair _ _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))) whole
  exact ⟨lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) whole,
    lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) n⟩

theorem Run.atomView (rel : R = equal ∨ R = member)
    (h : TermScope d d d f p) (k : TermScope d (S d) (S d) g q)
    (run : Run d (atom d f g R) (atomAt d p q R) C s u) :
    ∃ a b m n, s = atom d a b R ∧ u = atomAt d m n R ∧
      Run d f p C a m ∧ Run d g q C b n ∧
      Stable (S d) a ∧ Stable (high (S d)) m ∧ Stable d b ∧ Stable (high d) n := by
  let P := fun i D s u => le i d → ∃ a b m n, s = atom d a b R ∧ u = atomAt d m n R ∧
    Run i f p D a m ∧ Run i g q D b n ∧
    Stable (S d) a ∧ Stable (high (S d)) m ∧ Stable d b ∧ Stable (high d) n
  have dp : Definable₄ P := by
    have df := run_def f p
    have dg := run_def g q
    have da := stable_def (S d)
    have db := stable_def d
    have dm := stable_def (high (S d))
    have dn := stable_def (high d)
    unfold Definable₄ P le atom atomAt exS andS allS impS negS H.pack
    simp only [List.foldr]
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply app₄ df
      | apply app₄ dg
      | apply app₁ da
      | apply app₁ db
      | apply app₁ dm
      | apply app₁ dn
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_ex
  have nd := diff (lt_succ_self d)
  have sd := lt_asymm (lt_succ_self d)
  suffices r : P d C s u from r (le_refl _)
  refine run.fold dp (fun _ => ⟨f,g,p,q,rfl,rfl,Run.start _ _,Run.start _ _,
    fun t => h.2.2.1 _ t sd nd.symm,fun t => h.2.2.2 _ t sd nd.symm,
    fun t => k.2.2.1 _ t (lt_irrefl d) nd,fun t => k.2.2.2 _ t (lt_irrefl d) nd⟩) ?_
  intro i D s u t j r w prev fc small lo bound hs hu below
  have hi := lt_of_lt_of_le (lt_succ_self i) below
  have hi' := lt_trans hi (lt_succ_self _)
  obtain ⟨a,b,m,n,rfl,rfl,left,right,sa,sm,sb,sn⟩ := prev (.inl hi)
  have ls := exLow (x := d) hs.view.1
  have lt' := exLow (x := high d) hu.view.1
  have ss := (exLow (x := S d) ls.2).1
  have st := (exLow (x := high (S d)) lt'.2).1
  obtain ⟨a',b',rfl,ha,hb⟩ := mapAtom rel (diff hi).symm (diff hi').symm hs
  obtain ⟨m',n',rfl,hm,hn⟩ := mapAtom rel (diff (Bounded.highLt hi)).symm
    (diff (Bounded.highLt hi')).symm hu
  exact ⟨a',b',m',n',rfl,rfl,left.extend fc small lo bound ha hm,
    right.extend fc small lo bound hb hn,sa.after (diff ss) ha,sm.after (diff st) hm,
    sb.after (diff ls.1) hb,sn.after (diff lt'.1) hn⟩

#check Run.atomView
#print axioms Run.atomView
end LTF.B.FromTape.Witness.Walk
