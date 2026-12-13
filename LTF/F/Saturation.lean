import LTF.F.Readback
import LTF.F.Signs

/-! From local finite tests to the positive diagram and a common edge.
The variables range over the names available in the schedule. -/

namespace LTF.F
open Bounded Signs

variable {R V : Type} {T : Trials R} {p : Cond} {n : Nat}

theorem stableFin {run : Nat → R → Prop} (Q : Fin n → R → Prop)
    (h : ∀ i, Stable run (Q i)) : Stable run (fun r => ∀ i, Q i r) := by
  induction n with
  | zero => exact always (fun _ i => Fin.elim0 i)
  | succ n ih =>
    have rest := ih (fun i => Q i.succ) (fun i => h i.succ)
    exact both (h 0) rest (fun r hz hs i => Fin.cases (motive := fun j => Q j r) hz hs i)

namespace Trials.Tasks

variable (D : T.Tasks) (hp : T.live p)

/-- A scheduled obligation with finite prerequisites. The first rule is
the local readiness test, the second decodes a completed task. -/
def request (D : T.Tasks) {p : Cond} (pre : Cond) (post : Cond → Prop) : Prop :=
  ∃ i k, ∀ j, k ≤ j → ∀ q, D.atStage p j q → pre ⊆ q →
    D.ready i q ∧ (D.done i q → post q)

theorem complete {pre : Cond} {post : Cond → Prop} (task : D.request (p := p) pre post)
    (picked : ∀ a ∈ pre, D.picked p hp a) :
    ∃ q, post q ∧ ∀ a ∈ q, D.picked p hp a := by
  obtain ⟨i, t, spec⟩ := task
  obtain ⟨n, hn⟩ := D.gather p hp pre picked
  let j := max n t
  have le : pre ⊆ (D.stage p hp j).val := by
    intro a ha
    exact D.mono p hp (Nat.le_max_left n t) (hn ha)
  have tj : t ≤ j := Nat.le_max_right n t
  have ready := (spec j tj _ (D.graph p hp j) le).1
  let k := max j (i+1) + 1
  have le' : pre ⊆ (D.stage p hp k).val := by
    intro a ha
    exact D.mono p hp (show j ≤ k by unfold k; omega) (le ha)
  exact ⟨_, (spec k (by unfold k; omega) _ (D.graph p hp k) le').2 (D.fair p hp i j ready),
    fun _ ha => ⟨k,ha⟩⟩

end Trials.Tasks

/-- Test codes for the raw names. The data are finite request patterns
and forbidden finite configurations. No global diagram is specified. -/
structure Schedule (D : T.Tasks) (p : Cond) (V : Type) where
  tag : {m : Nat} → Raw m → (Fin m → V) → Bool → Nat
  atom : Nat → List V → Nat
  link : V → V → Nat
  edge : R → Edge V
  atomCode : ∀ {m} (r : Nat) (xs : List (Fin m)) ρ,
    tag (.atom r xs) ρ true = atom r (xs.map ρ)
  negCode : ∀ {m} (a : Raw m) ρ, tag (.neg a) ρ true = tag a ρ false
  decide : ∀ {m} (a : Raw m) ρ, D.request (p := p) [] (fun q =>
    tag a ρ true ∈ q ∨ tag a ρ false ∈ q)
  split : ∀ {m} (a b : Raw m) ρ, D.request (p := p) [tag (.both a b) ρ true]
    (fun q => tag a ρ true ∈ q ∧ tag b ρ true ∈ q)
  name : ∀ {m} (a : Raw (m+1)) ρ, D.request (p := p) [tag (.ex a) ρ true]
    (fun q => ∃ x, tag a (Signs.push x ρ) true ∈ q)
  image : ∀ x, D.request (p := p) [] (fun q => ∃ y, link x y ∈ q)
  noBoth : ∀ {m} (a b : Raw m) ρ,
    ¬ T.live [tag (.both a b) ρ false, tag a ρ true, tag b ρ true]
  noEx : ∀ {m} (a : Raw (m+1)) ρ x,
    ¬ T.live [tag (.ex a) ρ false, tag a (Signs.push x ρ) true]
  carry : ∀ r, T.good r → ∀ c : Claim V,
    T.holds r (tag c.formula c.env c.sign) → (edge r).carries c
  pair : ∀ r, T.good r → ∀ x y, T.holds r (link x y) →
    (edge r).act x = (edge r).extend y

namespace Schedule

variable {D : T.Tasks} (S : Schedule D p V) (hp : T.live p)

def selected (a : Raw n) (ρ : Fin n → V) (sign : Bool) :=
  D.picked p hp (S.tag a ρ sign)

theorem images (x : V) : ∃ y, D.picked p hp (S.link x y) := by
  obtain ⟨_, ⟨y,hy⟩, hall⟩ := D.complete hp (S.image x) (by simp)
  exact ⟨y,hall _ hy⟩

noncomputable def shift (x : V) := Classical.choose (S.images hp x)

theorem uniqueSign {a : Raw n} {ρ : Fin n → V}
    (h : S.selected hp a ρ true) (g : S.selected hp a ρ false) : False := by
  obtain ⟨r,hg,_,ht⟩ := D.common p hp [S.tag a ρ true, S.tag a ρ false]
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact h
      · exact g) 0
  have u := S.carry r hg ⟨n,a,ρ,true⟩ (ht (S.tag a ρ true) (by simp))
  have v := S.carry r hg ⟨n,a,ρ,false⟩ (ht (S.tag a ρ false) (by simp))
  cases (S.edge r).coherent u.1 v.1

def diagram : Diagram V where
  mark := fun {_} a ρ s => S.selected hp a ρ s
  deny := fun {_} a ρ s => S.selected hp a ρ (!s)
  rel := fun r xs => D.picked p hp (S.atom r xs)
  total := by
    intro _ a ρ
    obtain ⟨q, hq, keep⟩ := D.complete hp (S.decide a ρ) (by simp)
    exact hq.imp (fun h => keep _ h) (fun h => keep _ h)
  oppose := by intro _ _ _ h; exact h
  clash := by intro _ _ _ h g; exact S.uniqueSign hp h g
  atom := by
    intro m r xs ρ
    unfold selected
    rw [S.atomCode]
  flip := by
    intro _ a ρ
    unfold selected
    rw [S.negCode]
  splitPos := by
    intro m a b ρ h
    obtain ⟨_, ⟨l,r⟩, keep⟩ := D.complete hp (S.split a b ρ)
      (by intro i hi; rw [List.mem_singleton.mp hi]; exact h)
    exact ⟨keep _ l, keep _ r⟩
  splitBlock := by
    intro m a b ρ h l r
    apply S.noBoth a b ρ
    apply D.common p hp
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact h
    · exact l
    · exact r
  pick := by
    intro m a ρ h
    obtain ⟨_, ⟨x,hx⟩, keep⟩ := D.complete hp (S.name a ρ)
      (by intro i hi; rw [List.mem_singleton.mp hi]; exact h)
    exact ⟨x,keep _ hx⟩
  exBlock := by
    intro m a ρ h x hx
    apply S.noEx a ρ x
    apply D.common p hp
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h
    · exact hx

theorem covers : Covers (S.diagram hp) (S.shift hp) := by
  intro cs m xs marks
  let key := fun c : Claim V => S.tag c.formula c.env c.sign
  have batchAux (l : List (Claim V)) (ok : ∀ c ∈ l, D.picked p hp (key c)) :
      Stable (D.run p hp) (fun r => ∀ c ∈ l, T.holds r (key c)) := by
    induction l with
    | nil => exact always (by simp)
    | cons c cs ih =>
      have hc := D.stable (a := key c) (hp := hp) (ok c (by simp))
      have ht := ih (fun d hd => ok d (by simp [hd]))
      refine both hc ht ?_
      intro r hu hv d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hu
      · exact hv d hd
  have batchLive := batchAux cs marks
  have pairs := stableFin (run := D.run p hp)
    (fun i r => T.holds r (S.link (xs i) (S.shift hp (xs i))))
    (fun i => D.stable (Classical.choose_spec (S.images hp (xs i))))
  obtain ⟨k,hk⟩ := joint batchLive pairs
  obtain ⟨r,hr⟩ := D.many p hp k
  obtain ⟨tests,links⟩ := hk k (Nat.le_refl k) r hr
  exact ⟨S.edge r, fun c hc => S.carry r hr.1 c (tests c hc),
    fun i => S.pair r hr.1 _ _ (links i)⟩

theorem elementary (a : Raw n) (ρ : Fin n → V) :
    (S.diagram hp).sat a ρ ↔ (S.diagram hp).sat a (S.shift hp ∘ ρ) :=
  Signs.elementary (S.covers hp) a ρ

#check diagram
#check elementary
#print axioms diagram
#print axioms elementary
end Schedule
end LTF.F
