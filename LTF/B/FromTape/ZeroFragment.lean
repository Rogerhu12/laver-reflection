import LTF.B.FromTape.ZeroAtoms
import LTF.B.FromTape.NoPrefix

/-! Closed blocks with propositional matrices on bottom, zero equality
and zero comparison. A bit set certifies closure under children of the
matrix. The certificate depends only on the arithmetic instance. It places
no conditions on unused digits in either translation or proof tapes. -/
namespace LTF.B.FromTape.ZeroFragment
open LTF.A.Model hiding slot
open LTF.I.Direct (independent)
open Laver.Arith (Proof Form)
open PropositionalRows (Matched Boundary)
open LTF.B.FromTape.Syntax (Formed)
open ZeroAtoms (input)
variable {M : Type} [Ops M]

def Closed (R : M → Prop) := ∀ p, R p →
  p = Bottom.bot ∨ p = input true ∨ p = input false ∨
    ∃ a b, R a ∧ R b ∧ (p = A.Model.node 8 a b ∨ p = A.Model.node 9 a b)

section
open LaverReflection
variable {n : Nat}

private def marked (k s x : T) : F :=
  both (less x k) (someLt (inc s) fun q =>
    someLt (power (N 2) x) fun r => eqn s (plus (LaverReflection.cons x q) r))

private def test : F := LaverReflection.three fun p k s =>
  let R := marked k s
  both (eqn (slot 3) (LaverReflection.cons (N 0) p)) (both (R p) (each fun t => arr (R t)
    (eitherF (eqn t (LaverReflection.node 10 (N 0) (N 0)))
    (eitherF (eqn t (LaverReflection.node 6 zeroCode zeroCode))
    (eitherF (eqn t (LaverReflection.node 7 zeroCode zeroCode))
    (LaverReflection.two fun a b => both (R a) (both (R b)
      (eitherF (eqn t (LaverReflection.node 8 a b)) (eqn t (LaverReflection.node 9 a b))))))))))

def fragment : Form 5 := test 5

private def V (e : Fin n → M) (t : T) := val e (t n)
private def Meets (e : Fin n → M) (p : F) := sat e (p n)

private theorem m_eq (e : Fin n → M) (x y : T) :
    Meets e (eqn x y) ↔ V e x = V e y := Iff.rfl
private theorem m_lt (e : Fin n → M) (x y : T) :
    Meets e (less x y) ↔ lt (V e x) (V e y) := Iff.rfl
private theorem m_and (e : Fin n → M) (p q : F) :
    Meets e (both p q) ↔ Meets e p ∧ Meets e q := sat_and ..
private theorem m_or (e : Fin n → M) (p q : F) :
    Meets e (eitherF p q) ↔ Meets e p ∨ Meets e q := by
  change (¬ Meets e p → Meets e q) ↔ _
  exact ⟨fun f => (Classical.em (Meets e p)).imp id f,
    fun h hn => h.resolve_left hn⟩
private theorem m_ex (e : Fin n → M) (p : T → F) :
    Meets e (someF p) ↔ ∃ x, Meets (ext x e) (p (slot n)) := sat_ex ..
private theorem m_all (e : Fin n → M) (p : T → F) :
    Meets e (each p) ↔ ∀ x, Meets (ext x e) (p (slot n)) := Iff.rfl
private theorem m_imp (e : Fin n → M) (p q : F) :
    Meets e (arr p q) ↔ (Meets e p → Meets e q) := Iff.rfl

theorem fragment_iff (ρ : Fin 5 → M) :
    sat ρ fragment ↔ ∃ p k s, ρ 1 = pair (num 0) p ∧ (lt p k ∧ bit s p) ∧
      Closed (fun x => lt x k ∧ bit s x) := by
  change Meets ρ test ↔ _
  simp only [test, marked, someLt, LaverReflection.three, LaverReflection.two,
    m_eq, m_lt, m_ex, m_and, m_or, m_all, m_imp]
  rfl
end

variable [IsPA M] {B c l p a b f : M} {R : M → Prop}

private theorem pairEq {i j k n : M} : pair i j = pair k n ↔ i = k ∧ j = n :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

/-- Singleton certificates exist in all PA models, even though the
outer pairing convention produces very large numbers. -/
theorem singleton (ρ : Fin 5 → M) (r : Bool)
    (h : ρ 1 = pair (num 0) (input r)) : sat ρ fragment := by
  let p : M := input r
  have d : Definable (fun t => t = p) := by definable
  obtain ⟨s,_,hs⟩ := comprehension d (S p)
  have lt₀ := lt_succ_self p
  refine (fragment_iff ρ).mpr ⟨p,S p,s,h,⟨lt₀,(hs _ lt₀).mpr rfl⟩,?_⟩
  intro t ht
  have e : t = input r := (hs t ht.1).mp ht.2
  cases r
  · exact .inr (.inr (.inl e))
  · exact .inr (.inl e)

private theorem atLeaf (cl : Closed R) (rp : R p) (bnd : Boundary p) :
    ∃ r, p = input r := by
  obtain ⟨u,v,e⟩ := bnd
  rcases cl p rp with rfl|h|h|⟨a,b,_,_,h⟩
  · simp [Bottom.bot,A.Model.node,pairEq,num_inj] at e
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩
  · rcases h with rfl|rfl <;> simp [A.Model.node,pairEq,num_inj] at e

private theorem below (cl : Closed R) {k : Nat} (hk : k = 8 ∨ k = 9)
    (rp : R (A.Model.node k a b)) : R a ∧ R b := by
  rcases cl _ rp with h|h|h|⟨i,j,hi,hj,e⟩
  · rcases hk with rfl|rfl <;> simp [Bottom.bot,A.Model.node,pairEq,num_inj] at h
  · rcases hk with rfl|rfl <;> simp [input,A.Model.node,pairEq,num_inj] at h
  · rcases hk with rfl|rfl <;> simp [input,A.Model.node,pairEq,num_inj] at h
  · rcases e with e|e
    · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj e).2
      exact ⟨hi,hj⟩
    · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj e).2
      exact ⟨hi,hj⟩

theorem matrix (ok : Translate.Checked B c l) (dr : Definable R) (cl : Closed R)
    (e : H.Seen B c l 1 [num 0,a,f]) (ra : R a) (hf : Formed f) : Matched a f := by
  let P := fun j => lt j l → ∀ p w, H.Digit B c j (H.pack 1 [num 0,p,w]) →
    R p → Formed w → Matched p w
  have dp : Definable P := by
    have dd := H.digit_def B c
    have dm := PropositionalRows.matched_def (M := M)
    have dw := Syntax.formed_def (M := M)
    unfold Definable P
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    · apply dp_all
      apply dp_all
      apply dp_imp
      · exact app₂ dd (dt_var 2) (dPair (dt_const (num 1)) (dPair (dt_const (num 0)) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
      · exact dp_imp (app₁ dr (dt_var 1))
          (dp_imp (app₁ dw (dt_var 0)) (app₂ dm (dt_var 1) (dt_var 0)))
  obtain ⟨j,hj,dj⟩ := e
  suffices t : P j from t hj a f dj ra hf
  apply strong_induction_on j dp
  intro n ih hn p w dig rp hw
  obtain ⟨r,hr,st⟩ := ok n hn
  rw [H.digit_unique hr dig] at st
  have get {s y : M} (h : H.Seen B c n 1 [num 0,s,y]) (rs : R s) (hy : Formed y) :
      Matched s y := by
    obtain ⟨k,hk,dk⟩ := h
    exact ih k hk (lt_trans hk hn) s y dk rs hy
  have endAt (bnd : Boundary p) : Matched p w := by
    obtain ⟨b,rfl⟩ := atLeaf cl rp bnd
    exact ZeroAtoms.actual b ok ⟨n,hn,dig⟩
  rcases st.matrix with ⟨rfl,rfl⟩|⟨s,t,y,z,row⟩
  · exact ⟨_,Translate.false_row (num 0),Pad.same hw⟩
  rcases row with ⟨_,_,eq⟩|⟨hs,ht,eq⟩|⟨_,_,eq⟩
  · exact endAt ⟨s,t,eq.imp And.left (fun h => Or.inl h.1)⟩
  · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := children hw
      have r := below cl (Or.inl rfl) rp
      exact (get hs r.1 h.1).imp (get ht r.2 h.2)
    · have h := children (Bottom.inner hw)
      have r := below cl (Or.inr rfl) rp
      exact (get hs r.1 h.1).conj (get ht r.2 (Bottom.inner h.2))
  · exact endAt ⟨s,t,.inr (.inr (eq.imp And.left And.left))⟩

theorem transfer (ρ : Fin 5 → M) (h : sat ρ fragment) (tr : sat ρ independent.translate)
    (wf : Formed (ρ 0)) : ∃ v, Ordinary (ρ 1) v ∧ Pad.Both (ρ 0) v := by
  obtain ⟨p,k,s,eq,rp,cl⟩ := (fragment_iff ρ).mp h
  obtain ⟨B,c,l,ok,root⟩ := Translate.read ρ tr
  rw [eq] at root
  have dr : Definable (fun x => lt x k ∧ bit s x) := by
    unfold bit pair S
    definable
  obtain ⟨v,d,both⟩ := matrix ok dr cl (matrix_of_empty ok root) rp wf
  rw [eq]
  exact ⟨v,Translate.empty_row d,both⟩

theorem noIndex :
    Proof [] (.imp fragment (.imp (.neg Source.hasIndex)
      (.imp independent.translate (.imp independent.proof result)))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro h
  obtain ⟨_,_,_,eq,_,_⟩ := (fragment_iff ρ).mp h
  have outside := unmarked_of_empty eq
  rw [sat,sat]
  intro absent
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨v,t,eq⟩ := transfer ρ h tr (sourceFormed ρ proof)
  obtain ⟨p,hp,hq,_⟩ := retainWithoutIndex ρ absent proof
  exact matching hq outside t (WellFormed.fromForm eq.1.2.1) (eq.1.2.2 p hp)

#check noIndex
#print axioms noIndex
end LTF.B.FromTape.ZeroFragment
