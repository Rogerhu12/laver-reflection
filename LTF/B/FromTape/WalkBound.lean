import LTF.B.FromTape.WalkStable

/-! Project the simultaneous opening history through a bounded
quantifier. The outer value binder remains unused by the child,
because each earlier temporary was above the entire bounded formula. -/
namespace LTF.B.FromTape.Witness.Walk.Bounded
open LTF.A.Model
open Source (equal member negS impS allS andS exS)
open Fresh (Shift)
open Translate (high guardAt)
open Translate.Graph (natZ)
open Change (Result diff)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {d f g p q C s u x y i t N a b r : M} {mode : Bool}

def body : Bool → M → M → M → M
  | true, x, G, b => allS x (impS G b)
  | false, x, G, b => exS x (andS G b)

def side (mode : Bool) (x y N f g : M) :=
  exS y (andS f (body mode x (andS N (member x y)) g))

def src (mode : Bool) (d f g : M) := side mode d (S d) (natZ d (S (S d))) f g
def dst (mode : Bool) (d p q : M) := side mode (high d) (high (S d)) (guardAt d) p q

private theorem dtSide {n : Nat} {f g : (Fin n → M) → M} (df : DT f) (dg : DT g) :
    DT (fun e => side mode x y N (f e) (g e)) := by
  cases mode <;>
    simp only [side,body,exS,andS,allS,member,impS,negS,H.pack,List.foldr] <;>
    repeat' first | assumption | apply dt_const | apply dt_pair

variable [IsPA M]

theorem pullBody (ne : x ≠ i) (h : Shift i t (body mode x N a) u) :
    ∃ G b, u = body mode x G b ∧ Shift i t N G ∧ Shift i t a b := by
  cases mode with
  | false =>
    obtain ⟨_,rfl,k⟩ := Change.pullEx ne h
    obtain ⟨G,b,rfl,p,q⟩ := Change.pullConj k
    exact ⟨G,b,rfl,p,q⟩
  | true =>
    obtain ⟨_,rfl,k⟩ := Change.pullAll h
    rcases k with ⟨e,_⟩|⟨_,k⟩
    · exact (ne e).elim
    obtain ⟨G,b,rfl,p,q⟩ := Change.pullImp k
    exact ⟨G,b,rfl,p,q⟩

private theorem pullSide (nx : x ≠ i) (ny : y ≠ i)
    (k : Result i t N N) (h : Shift i t (side mode x y N f g) u) :
    ∃ a b, u = side mode x y N a b ∧ Shift i t f a ∧ Shift i t g b := by
  obtain ⟨_,rfl,opened⟩ := Change.pullEx (i := y)
    (a := andS f (body mode x (andS N (member x y)) g)) ny h
  obtain ⟨a,_,rfl,left,right⟩ := Change.pullConj (a := f)
    (c := body mode x (andS N (member x y)) g) opened
  obtain ⟨G,b,rfl,z,w⟩ := pullBody nx right
  have keep : Result i t (member x y) (member x y) :=
    Result.mem (.inr ⟨nx,rfl⟩) (.inr ⟨ny,rfl⟩)
  have e := (k.conj keep) G z
  subst G
  exact ⟨a,b,rfl,left,w⟩

private theorem above (h : lt (exS y a) t) : lt y t :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _))
    (lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) h)

theorem highPos (d : M) : num 0 ≠ high d :=
  diff (lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 3)) (le_add_left _ _))

theorem highLt (h : lt i d) : lt (high i) (high d) := add_lt_add_right h (num 3)

theorem project (stable : Stable (S d) g) (stable' : Stable (high (S d)) q)
    (h : Run d (src mode d f g) (dst mode d p q) C s u) :
    ∃ a b m n, s = src mode d a b ∧ u = dst mode d m n ∧
      Run d f p C a m ∧ Run d g q C b n ∧ Stable (S d) b ∧ Stable (high (S d)) n := by
  let P := fun i D s u => le i d → ∃ a b m n, s = src mode d a b ∧ u = dst mode d m n ∧
    Run i f p D a m ∧ Run i g q D b n ∧ Stable (S d) b ∧ Stable (high (S d)) n
  have dp : Definable₄ P := by
    have df := run_def f p
    have dg := run_def g q
    have ds := stable_def (S d)
    have dt := stable_def (high (S d))
    unfold Definable₄ P src dst le
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dtSide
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
  suffices k : P d C s u from k (le_refl _)
  refine h.fold dp (fun _ => ⟨f,g,p,q,rfl,rfl,Run.start _ _,Run.start _ _,stable,stable'⟩) ?_
  intro i D s u t j r w e fc small lo bound hs hu below
  have hin := lt_of_lt_of_le (lt_succ_self i) below
  have hi := lt_trans hin (lt_succ_self _)
  obtain ⟨a,b,m,n,rfl,rfl,hf,hg,sb,sn⟩ := e (.inl hin)
  have srcKeep : Source.Change i t d d := .inr ⟨Ne.symm (diff hin),rfl⟩
  have dstKeep : Source.Change (high i) t (high d) (high d) :=
    .inr ⟨Ne.symm (diff (highLt hin)),rfl⟩
  have srcGuard := Result.natural srcKeep (lt_trans hi (lt_succ_self _))
  have dstGuard := Result.localize dstKeep (highPos i)
  obtain ⟨a',b',rfl,ha,hb⟩ := pullSide (mode := mode)
    (Ne.symm (diff hin)) (Ne.symm (diff hi)) srcGuard hs
  obtain ⟨m',n',rfl,hm,hn⟩ := pullSide (mode := mode)
    (Ne.symm (diff (highLt hin))) (Ne.symm (diff (highLt hi))) dstGuard hu
  exact ⟨a',b',m',n',rfl,rfl,hf.extend fc small lo bound ha hm,
    hg.extend fc small lo bound hb hn,sb.after (diff (above hs.view.1)) hb,
    sn.after (diff (above hu.view.1)) hn⟩

#check project
#print axioms project
end LTF.B.FromTape.Witness.Walk.Bounded
