import LTF.H.TotalTerm

/-! # Availability through the endpoint of a bounded quantifier

For each assignment of the given arity, every sufficiently large cutoff
forces availability in all closed tables. The common cutoff for a binder
covers the whole interval through its bound, including a zero bound. -/

namespace LTF.H
open LTF.A.Model hiding Closed
open LTF.A.Model.Cutoff
variable {M : Type} [Ops M] [IsPA M] {a l c x y B s u : M}

namespace Total

def Available (c a B : M) :=
  lt c B ∧ lt a B ∧ ∀ s u, A.Model.Closed B s u → mark s c a

def MatrixOK (c l : M) : Prop := ∀ a, Drops a l (num 0) → Large (Available c a)

omit [IsPA M] in
private theorem children_def (c a : M) :
    Definable₂ (fun i => Available c (pair i a)) := by
  unfold Definable₂ Available
  repeat' first
    | apply dp_closed | apply dp_mark | apply dp_lt
    | apply dt_var | apply dt_const | apply dt_pair
    | apply dp_and | apply dp_all | apply dp_imp

theorem matrix_def : Definable₂ (MatrixOK (M := M)) := by
  unfold Definable₂ MatrixOK Large Available
  repeat' first
    | apply dp_drops | apply dp_closed | apply dp_mark | apply dp_lt
    | apply dt_var | apply dt_const
    | apply dp_and | apply dp_all | apply dp_imp | apply dp_ex

private theorem atom (hx : Eval x a) (hy : Eval y a)
    (h : c = node 6 x y ∨ c = node 7 x y) : Large (Available c a) := by
  obtain ⟨v,tx⟩ := hx
  obtain ⟨w,ty⟩ := hy
  apply (((Large.bound c).both (Large.bound a)).both (tx.both ty)).map
  rintro B ⟨⟨hc,ha⟩,t,r⟩
  refine ⟨hc,ha,?_⟩
  intro s u cl
  obtain ⟨eq,less⟩ := ((cl a ha).2 x t.1 y r.1).1 v w t r
  rcases h with rfl | rfl
  · exact (eq hc).1
  · exact (less hc).1

private theorem logic (hx : Large (Available x a)) (hy : Large (Available y a))
    (h : c = node 8 x y ∨ c = node 9 x y) : Large (Available c a) := by
  apply ((Large.bound c).both (hx.both hy)).map
  rintro B ⟨hc,t,r⟩
  refine ⟨hc,t.2.1,?_⟩
  intro s u cl
  obtain ⟨imp,conj⟩ := ((cl a t.2.1).2 x t.1 y r.1).2.1 (t.2.2 s u cl) (r.2.2 s u cl)
  rcases h with rfl | rfl
  · exact (imp hc).1
  · exact (conj hc).1

private theorem binder (hx : Eval x a) (hy : ∀ i, Large (Available y (pair i a)))
    (h : c = node 11 x y ∨ c = node 12 x y) : Large (Available c a) := by
  obtain ⟨v,tx⟩ := hx
  have children := collect (S v) (fun i => Available y (pair i a)) (children_def y a) hy
  apply (((Large.bound c).both (Large.bound a)).both (tx.both children)).map
  rintro B ⟨⟨hc,ha⟩,t,r⟩
  refine ⟨hc,ha,?_⟩
  intro s u cl
  have hyB := (r _ (zero_lt_succ v)).1
  obtain ⟨all,ex⟩ := ((cl a ha).2 x t.1 y hyB).2.2 v t
    (fun i hi => ⟨(r i hi).2.1,(r i hi).2.2 s u cl⟩)
  rcases h with rfl | rfl
  · exact (all hc).1
  · exact (ex hc).1

private theorem total_closed
    (terms : ∀ c l, lt c B → lt l B → (mark s c l ↔ TermOK c l))
    (matrices : ∀ c l, lt c B → lt l B → (mark u c l ↔ MatrixOK c l)) :
    Closed B s u := by
  intro c hc l hl small x hx y hy
  have tg : ∀ z, lt z c → mark s z l → TermOK z l :=
    fun z hz => (terms z l (lt_trans hz hc) hl).mp
  have mg : ∀ z, lt z c → mark u z l → MatrixOK z l :=
    fun z hz => (matrices z l (lt_trans hz hc) hl).mp
  refine ⟨fun st => (terms c l hc hl).mpr (term_step tg hx hy st), ?_⟩
  intro st
  apply (matrices c l hc hl).mpr
  intro a d
  rcases st with rfl | ⟨⟨mx,my⟩,h⟩ | ⟨⟨mx,my⟩,h⟩ | ⟨⟨mx,my⟩,h⟩
  · apply ((Large.bound (node 10 (num 0) (num 0) : M)).both (Large.bound a)).map
    rintro D ⟨hp,ha⟩
    exact ⟨hp,ha,fun _ _ cl => ((cl a ha).1 hp).1⟩
  · exact atom (tg x hx mx a d) (tg y hy my a d) h
  · exact logic (mg x hx mx a d) (mg y hy my a d) h
  · have hs : lt (S l) B := by
      rcases h with rfl | rfl <;> exact (split_lt (smallBinder small)).2
    have body := (matrices y _ (lt_trans hy hc) hs).mp my
    exact binder (tg x hx mx a d) (fun i => body _ (drops_next i d)) h

theorem recognized_total (h : Recognized B c l) (hc : lt c B) (hl : lt l B) :
    MatrixOK c l := by
  obtain ⟨s,hs,ts⟩ := square (term_def (M := M)) B
  obtain ⟨u,hu,bs⟩ := square (matrix_def (M := M)) B
  exact (bs c l hc hl).mp (h s hs u hu (total_closed ts bs))

end Total

theorem available_large {k p : M} (f : Formed (pair k p) l) (d : Drops a (add l k) (num 0)) :
    Large (Total.Available p a) := by
  obtain ⟨k',hk,p',hp,e,r⟩ := (formed_iff ..).mp f
  obtain ⟨ek,ep⟩ := pair_inj e
  subst k'
  subst p'
  have b : lt (add p (add l k)) (add (add (pair k p) (pair k p)) l) := by
    rw [add_comm l k, ← add_assoc]
    exact add_lt_add_right (lt_trans (add_lt_add_right hp _) (add_lt_add_left hk _)) _
  exact Total.recognized_total r (split_lt b).1 (split_lt b).2 a d

theorem available {k p : M} (f : Formed (pair k p) l) (d : Drops a (add l k) (num 0)) :
    ∃ B, lt p B ∧ lt a B ∧ ∀ s u, A.Model.Closed B s u → mark s p a := by
  obtain ⟨L,h⟩ := available_large f d
  exact ⟨S L,h _ (lt_succ_self L)⟩

end LTF.H
