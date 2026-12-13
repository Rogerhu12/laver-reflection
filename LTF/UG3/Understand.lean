import LTF.UG3.Realize

/-! Semantic step for a quantified formula.
    Updating an arbitrary assignment and reading an arbitrary switched
    assignment give both directions of the same relativized test. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Three (switched)
open Coordinates (replace Assigned)

variable {Γ : List Formula} {s k v r c y t i n : Nat} {p q w : Formula} {vals : Nat → Nat}

def link (u : Seq Γ (iff p q)) (d : Seq Γ (iff q w)) : Seq Γ (iff p w) :=
  Seq.pair (Seq.intro (d.first.weak.mp (u.first.weak.mp Seq.top)))
    (Seq.intro (u.second.weak.mp (d.second.weak.mp Seq.top)))

private def incoming (hs : Valid s) (hk : 80 ≤ k) (hc : 80 ≤ c) (hv : v < 10) (hr : r < 10)
    (st : s < t) (kt : k < t) (ct : c < t) :
    Seq Γ (iff (ranging v r s k c) (all t (test v r s k c t))) := by
  have a : Auxiliary 57 := by unfold Auxiliary; decide
  have b : Auxiliary t := Or.inr (Or.inr (by omega))
  have d : 57 ≠ t := by omega
  have f := hs.away 57 (by decide) (by decide)
  have g : 57 ≠ k := by omega
  have h : 57 ≠ c := by omega
  have m : Seq (ranging v r s k c::Γ) (all 57 (test v r s k c 57)) := Seq.top
  have z : Seq (all t (test v r s k c t)::Γ) (all t (test v r s k c t)) := Seq.top
  exact Seq.pair (renameTest m hv hr a b d f g h (Nat.ne_of_lt st).symm (Nat.ne_of_lt kt).symm (Nat.ne_of_lt ct).symm).intro
    (renameTest z hv hr b a d.symm (Nat.ne_of_lt st).symm (Nat.ne_of_lt kt).symm (Nat.ne_of_lt ct).symm f g h).intro

def universal (move : Changes v) (hv : v < 10) (hr : r < 10)
    (hs : Valid s) (hk : 80 ≤ k) (hc : 80 ≤ c)
    (sy : s < y) (ky : k < y) (cy : c < y) (yt : y < t)
    (m : Seq Γ (maps s 6 v)) (a : Seq Γ (mem k 6))
    (body : Seq (branch v s k y t::Γ) (iff (query r c t) p))
    (ft : Fresh t Γ) (fy : Fresh y Γ) (f0 : p.occurs t = false) :
    Seq Γ (iff (ranging v r s k c) (all y (imp (mem y v) p))) := by
  let l := all t (test v r s k c t)
  let u := all y (imp (mem y v) p)
  let Δ := mem y v::l::Γ
  let Ω := switched v k s t::u::Γ
  have h : Auxiliary y := Or.inr (Or.inr (by omega))
  have j : 20 ≤ y := by omega
  have b : y ≠ v := by omega
  have d : y ≠ r := by omega
  have e : t ≠ v := by omega
  have f1 : (mem y v).occurs t = false := by simp [occurs,(Nat.ne_of_lt yt).symm,e]
  have f3 : (switched v k s t).occurs y = false := by
    simp [switched,conj,occurs,mapFree h (Nat.ne_of_lt yt) b,offFree h (Nat.ne_of_lt ky).symm (Nat.ne_of_lt sy).symm (Nat.ne_of_lt yt)]
  have f4 := queryFree j d (Nat.ne_of_lt cy).symm (Nat.ne_of_lt yt)
  have f2 : l.occurs y = false := by simp [l,test,occurs,f3,f4]
  have f5 : u.occurs t = false := by simp [u,occurs,f0,(Nat.ne_of_lt yt).symm,e]
  have x : Seq Δ l := Seq.top.weak
  have z : Seq Ω u := Seq.top.weak
  have forward : Seq Δ p := by
    have a0 : Seq Δ (ex t (branch v s k y t)) :=
      update move hv hs hk (by omega) (by omega) (by omega) yt m.weak.weak a.weak.weak Seq.top
    apply Seq.obtainEx a0 _ ((ft.cons (by simp [l,occurs])).cons f1) f0
    have t0 : Seq (branch v s k y t::Δ) (branch v s k y t) := Seq.top
    have w := x.spec.weak.mp (Seq.pair t0.first t0.second.first)
    exact (body.first.intro.weak.weak.weak.mp t0).mp w
  have backward : Seq Ω (query r c t) := by
    have t0 : Seq Ω (switched v k s t) := Seq.top
    have e0 := nameValue move hv hk ky yt a.weak.weak t0.first
    apply Seq.obtainEx e0 _ ((fy.cons (by simp [u,occurs])).cons f3) f4
    let q0 := conj (mem y v) (query t k y)
    have z0 : Seq (q0::Ω) q0 := Seq.top
    have b0 : Seq (q0::Ω) (branch v s k y t) :=
      Seq.pair t0.first.weak (Seq.pair t0.second.weak z0.second)
    exact (body.second.intro.weak.weak.weak.mp b0).mp (z.spec.weak.mp z0.first)
  have w := Seq.pair (Seq.gen y forward.intro (fy.cons f2)).intro
    (Seq.gen t backward.intro (ft.cons f5)).intro
  exact link (incoming hs hk hc hv hr (by omega) (by omega) (by omega)) w

theorem occursBelow (d : p.bound ≤ n) (e : p.occurs i = true) : i < n := by
  induction p with
  | eq a b | mem a b =>
    simp [bound] at d
    simp [occurs] at e
    omega
  | neg p hp => exact hp d e
  | imp p q hp hq =>
    simp only [bound] at d
    simp [occurs] at e
    rcases e with h|h
    · exact hp (by omega) h
    · exact hq (by omega) h
  | all j p hp =>
    simp only [bound] at d
    simp [occurs] at e
    exact hp (by omega) e.2

theorem named (i : Nat) : 80 ≤ Slots.name i := by unfold Slots.name; omega

abbrev Distinct (Γ : List Formula) (n : Nat) :=
  ∀ i j, i < n → j < n → i ≠ j → Seq Γ (neg (eq (Slots.name i) (Slots.name j)))

def reassigned (h : p.bound ≤ n) (hi : i < n)
    (hs : Valid s) (ht : Valid t) (hv : ∀ j, Valid (vals j))
    (q0 : Distinct Γ n)
    (d : Seq Γ (off (Slots.name i) s t)) (a : Seq Γ (query t (Slots.name i) y))
    (w : Assigned Γ s Slots.name vals (all i p)) :
    Assigned Γ t Slots.name (replace vals i y) p := by
  intro j hj
  by_cases e : i = j
  · subst j
    simpa [replace] using a
  · have r : (all i p).occurs j = true := by simp [occurs,Ne.symm e,hj]
    have k := q0 j i (occursBelow h hj) hi (Ne.symm e)
    have m := invoke (Seq.mp.liftTree (Δ := Γ) sameProof) sameUniform
      hs ht (high (named i)) (high (named j)) (hv j)
    simpa only [replace,if_neg e] using ((m.mp d).mp k).mp (w j r)

end LTF.UG3.Arity
