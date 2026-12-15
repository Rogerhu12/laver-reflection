import LTF.B.FromTape.ScanCore
import LTF.B.FromTape.History
import LTF.H.Length

/-! Existence of outputs in every PA model. The inductive predicate for
a recursion asks for a *single* value common to all closed tables. -/
namespace LTF.B.FromTape.Scan
open LTF.A.Model
open LTF.B.HeadCheck
open Raw.TapeAux

variable {M : Type} [Ops M]

variable [IsPA M] {u v x k : M} {a b f : Raw.A}

theorem witness (h : le u v) : ∃ t, v = add u t := by
  rcases h with h|rfl
  · obtain ⟨t,e⟩ := lt_iff_add.mp h
    exact ⟨S t,e⟩
  · exact ⟨num 0,(add_zero _).symm⟩

private theorem reach (x d k : M) (h : ∀ u : M, ∃ v, Runs f u v) :
    ∃ y, Reach f x d k y := by
  have dr := reach_def f x d
  have dp : Definable (fun i : M => ∃ y, Reach f x d i y) := by
    change DP (fun e : Fin 1 → M => ∃ y, Reach f x d (e 0) y)
    apply dp_ex
    exact app₂ dr (dt_var 1) (dt_var 0)
  apply induction_on (P := fun i => ∃ y, Reach f x d i y) k dp
  · exact ⟨d, fun _ hs => hs.1⟩
  · rintro i ⟨y,hy⟩
    obtain ⟨z,hz⟩ := h (pair x (pair i y))
    exact ⟨z,hy.step hz⟩

theorem total (a : Raw.A) (x : M) : ∃ y, Runs a x y := by
  induction a generalizing x with
  | id => exact ⟨x,idRun _⟩
  | lit n => exact ⟨_,litRun n x⟩
  | pair a b ha hb =>
    obtain ⟨u,hu⟩ := ha x
    obtain ⟨v,hv⟩ := hb x
    exact ⟨_,pairRun hu hv⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha x
    obtain ⟨v,hv⟩ := hb x
    exact ⟨_,addRun hu hv⟩
  | sub a b ha hb =>
    obtain ⟨u,hu⟩ := ha x
    obtain ⟨v,hv⟩ := hb x
    by_cases h : lt v u
    · obtain ⟨y,hy⟩ := witness (le_of_lt h)
      exact ⟨y,subRun hu hv (by rw [add_comm,hy])⟩
    · exact ⟨_,subZero hu hv (witness (le_of_not_lt h))⟩
  | hd a ha =>
    obtain ⟨u,hu⟩ := ha x
    rcases H.zero_or_pair u with rfl|⟨p,q,rfl⟩
    · exact ⟨_,hdZero hu⟩
    · exact ⟨p,hdRun hu⟩
  | tl a ha =>
    obtain ⟨u,hu⟩ := ha x
    rcases H.zero_or_pair u with rfl|⟨p,q,rfl⟩
    · exact ⟨_,tlZero hu⟩
    · exact ⟨q,tlRun hu⟩
  | comp f g hf hg =>
    obtain ⟨u,hu⟩ := hg x
    obtain ⟨v,hv⟩ := hf u
    exact ⟨v,compRun hu hv⟩
  | ite a b c d ha hb hc hd =>
    obtain ⟨u,hu⟩ := ha x
    obtain ⟨v,hv⟩ := hb x
    by_cases h : u = v
    · subst v
      obtain ⟨y,hy⟩ := hc x
      exact ⟨y,ifPos hu hv hy⟩
    · obtain ⟨y,hy⟩ := hd x
      exact ⟨y,ifNeg hu hv h hy⟩
  | prim a b f ha hb hf =>
    obtain ⟨d,hd⟩ := ha x
    obtain ⟨n,hn⟩ := hb x
    obtain ⟨y,hy⟩ := reach x d n hf
    exact ⟨y,primRun hd hn hy⟩

theorem eitherRight (hb : Runs b x (num 1)) : Runs (either a b) x (num 1) := by
  obtain ⟨u,hu⟩ := total a x
  by_cases h : u = num 1
  · subst u
    exact eitherLeft hu
  · exact ifNeg hu (litRun 1 x) h hb

/-- A reference is read by exactly the specified internal number of tails. -/
theorem dropRun (hp : Runs a x u) (hi : Runs b x k) (h : Drops u k v) :
    Runs (.iter Raw.A.id.tl a b) x v := by
  apply iterRun hp hi
  intro s hs
  have hd := drops_def u
  have d : Definable (fun i => le i k → ∀ z, Drops u i z → mark s i z) := by
    unfold le mark bit pair S
    definable
  suffices aux : le k k → ∀ z, Drops u k z → mark s k z from aux (le_refl _) v h
  apply induction_on k d
  · intro _ z hz
    rw [drops_zero.mp hz]
    exact hs.1
  · intro i ih e z hz
    obtain ⟨y,_,_,_,_,hh⟩ := drops_pair.mp hz
    have l := le_trans (le_of_lt (lt_succ_self i)) e
    exact hs.2 i (witness l) _ z (ih l _ hh) (tlRun (idRun _))

end LTF.B.FromTape.Scan

