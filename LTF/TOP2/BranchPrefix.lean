import LTF.TOP2.LabelProfiles

/-!
# Choosing coherent finite prefixes in arbitrary PA models

A certificate at k is a bit set u satisfying a fixed arithmetical
predicate P k u. The certificates need not be nested. For each internal
index i we give priority to bit zero if arbitrarily late certificates
extending the previous prefix still admit zero. The prefix at any
internal length has arbitrarily late extensions in the original family.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] {P : M → M → Prop} {n s t i : M}

def Agree (n s t : M) := ∀ i, lt i n → (bit s i ↔ bit t i)

def Live (P : M → M → Prop) (n s : M) :=
  ∀ b, ∃ k u, lt b k ∧ P k u ∧ Agree n s u

def Must (P : M → M → Prop) (i s : M) :=
  ∃ b, ∀ k u, lt b k → P k u → Agree i s u → bit u i

def Chosen (P : M → M → Prop) (n s : M) :=
  Live P n s ∧ ∀ i, lt i n → bit s i → Must P i s

def Read (P : M → M → Prop) (i : M) :=
  ∃ n s, lt i n ∧ Chosen P n s ∧ bit s i

def Late (P : M → M → Prop) := ∀ b, ∃ k u, lt b k ∧ P k u

theorem Agree.symm (a : Agree n s t) : Agree n t s :=
  fun j hj => (a j hj).symm

theorem Agree.trans {u : M} (a : Agree n s t) (b : Agree n t u) :
    Agree n s u := fun j hj => (a j hj).trans (b j hj)

variable [IsPA M]

theorem Agree.down (a : Agree n s t) (h : lt i n) : Agree i s t :=
  fun j hj => a j (lt_trans hj h)

theorem Agree.next (a : Agree n s t) (e : bit s n ↔ bit t n) :
    Agree (S n) s t := by
  intro j h
  rcases lt_succ.mp h with h|rfl
  · exact a j h
  · exact e

omit [IsPA M] in
theorem Must.move (h : Must P i s) (a : Agree i s t) : Must P i t := by
  obtain ⟨b,f⟩ := h
  exact ⟨b,fun k u hk hu c => f k u hk hu (a.trans c)⟩

omit [IsPA M] in
theorem zeros (no : ¬ Must P n s) (b : M) :
    ∃ k u, lt b k ∧ P k u ∧ Agree n s u ∧ ¬ bit u n := by
  apply Classical.byContradiction
  intro none
  apply no
  exact ⟨b,fun k u hk hu a =>
    Classical.byContradiction (fun neg => none ⟨k,u,hk,hu,a,neg⟩)⟩

theorem Live.extend (l : Live P n s) :
    ∃ t, Live P (S n) t ∧ Agree n s t ∧ (bit t n → Must P n s) := by
  by_cases pos : Must P n s
  · have one (b : M) : ∃ k u, lt b k ∧ P k u ∧ Agree n s u ∧ bit u n := by
      obtain ⟨c,f⟩ := pos
      obtain ⟨k,u,hk,hu,a⟩ := l (add b c)
      exact ⟨k,u,lt_of_le_of_lt (le_add_right b c) hk,hu,a,
        f k u (lt_of_le_of_lt (le_add_left b c) hk) hu a⟩
    obtain ⟨_,t,_,_,a,p⟩ := one (num 0)
    refine ⟨t,?_,a,fun _ => pos⟩
    intro b
    obtain ⟨k,u,hk,hu,c,q⟩ := one b
    exact ⟨k,u,hk,hu,(a.symm.trans c).next ⟨fun _ => q,fun _ => p⟩⟩
  · obtain ⟨_,t,_,_,a,p⟩ := zeros pos (num 0)
    refine ⟨t,?_,a,fun h => (p h).elim⟩
    intro b
    obtain ⟨k,u,hk,hu,c,q⟩ := zeros pos b
    exact ⟨k,u,hk,hu,(a.symm.trans c).next
      ⟨fun h => (p h).elim,fun h => (q h).elim⟩⟩

theorem Chosen.extend (c : Chosen P n s) : ∃ t, Chosen P (S n) t := by
  obtain ⟨t,l,a,h⟩ := Live.extend c.1
  refine ⟨t,l,?_⟩
  intro j hj yes
  rcases lt_succ.mp hj with lt|e
  · exact (c.2 j lt ((a j lt).mpr yes)).move (a.down lt)
  · subst j
    exact (h yes).move a

omit [IsPA M] in
private theorem canDefine (P : M → M → Prop) (d : Definable₂ P) :
    Definable₂ (Chosen P) := by
  have db : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  have dl : Definable₂ (Live P) := by
    unfold Live Agree
    definable
  have dm : Definable₂ (Must P) := by
    unfold Must Agree
    definable
  unfold Chosen
  definable

theorem Late.chosen (l : Late P) (d : Definable₂ P) (n : M) :
    ∃ s, Chosen P n s := by
  have dp : Definable (fun i => ∃ s, Chosen P i s) :=
    dp_ex (R := fun e : Fin 1 → M => fun s => Chosen P (e 0) s)
      (app₂ (canDefine P d) (dt_var 1) (dt_var 0))
  apply induction_on n dp
  · refine ⟨num 0,?_,fun i hi => (not_lt_zero i hi).elim⟩
    intro b
    obtain ⟨k,u,hk,hu⟩ := l b
    exact ⟨k,u,hk,hu,fun j hj => (not_lt_zero j hj).elim⟩
  · rintro k ⟨s,c⟩
    exact c.extend

theorem Chosen.force {m : M} (a : Chosen P n s) (b : Chosen P m t)
    (hn : lt i n) (hm : lt i m) (e : Agree i s t) (yes : bit s i) :
    bit t i := by
  obtain ⟨j,f⟩ := a.2 i hn yes
  obtain ⟨k,u,hk,hu,c⟩ := b.1 j
  exact (c i hm).mpr (f k u hk hu (e.trans (c.down hm)))

theorem Chosen.unique {m : M} (a : Chosen P n s) (b : Chosen P m t)
    (hn : lt i n) (hm : lt i m) : bit s i ↔ bit t i := by
  let D := fun j => lt j n → lt j m → Agree j s t
  have dp : Definable D := by
    have db : Definable₂ (bit (M := M)) := by
      unfold Definable₂ bit pair S
      definable
    unfold D Agree
    definable
  have agree : D i := by
    apply induction_on i dp
    · exact fun _ _ j hj => (not_lt_zero j hj).elim
    · intro j ih h g
      have jn := lt_trans (lt_succ_self j) h
      have jm := lt_trans (lt_succ_self j) g
      have e := ih jn jm
      exact e.next ⟨a.force b jn jm e,b.force a jm jn e.symm⟩
  have e := agree hn hm
  exact ⟨a.force b hn hm e,b.force a hm hn e.symm⟩

/-- For every internal initial segment and any prescribed lower bound,
a single original certificate agrees with the fixed branch throughout
that segment. No assumption of coherence among the certificates. -/
theorem Late.matchAt (l : Late P) (d : Definable₂ P) (n b : M) :
    ∃ k u, lt b k ∧ P k u ∧ ∀ i, lt i n → (Read P i ↔ bit u i) := by
  obtain ⟨s,c⟩ := l.chosen d n
  obtain ⟨k,u,hk,hu,a⟩ := c.1 b
  refine ⟨k,u,hk,hu,fun i hi => Iff.trans ?_ (a i hi)⟩
  exact ⟨fun ⟨_,_,hj,e,yes⟩ => (e.unique c hj hi).mp yes,
    fun yes => ⟨n,s,hi,c,yes⟩⟩

#print axioms Late.chosen
#print axioms Chosen.unique
#print axioms Late.matchAt
end LTF.TOP2.Branch
