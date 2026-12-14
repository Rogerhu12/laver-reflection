import LTF.A.HoldsComplete
import LTF.A.FormationInduction
import LTF.A.AssignmentAccess
import LTF.H.Length

/-! Availability of a value at either sign, for arbitrary recognized
codes. The induction is on the internal grammar. In particular the
argument does not quote a standard formula for the matrix. -/
namespace LTF.F.Live
open LTF.A.Model LTF.A.Model.Cutoff

variable {M : Type} [Ops M] [IsPA M]

def TermTotal (x d : M) : Prop :=
  ∀ a, Drops a d (num 0) → ∃ v B, TB B x a v

def Visible (c a B : M) : Prop :=
  lt c B ∧ lt a B ∧ ∀ p q, Closed B p q → mark p c a

def FormTotal (c d : M) : Prop :=
  ∀ a, Drops a d (num 0) → Large (Visible c a)

local macro "total_def" : tactic =>
  `(tactic| repeat' first
    | apply H.dp_drops
    | apply dp_tb
    | apply dp_closed
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex)

theorem termTotalDef : Definable₂ (TermTotal (M := M)) := by
  unfold Definable₂ TermTotal
  total_def

theorem formTotalDef : Definable₂ (FormTotal (M := M)) := by
  unfold Definable₂ FormTotal Large Visible
  total_def

theorem childDef (c a : M) : Definable₂ (fun i => Visible c (pair i a)) := by
  unfold Definable₂ Visible
  total_def

variable {x y c d a u v w : M}

private theorem leaf (x : M) (st : ∀ R, TStep R a c v x (num 0) (num 0) (num 0)) :
    ∃ B, TB B c a v := by
  let B := S (add (add c v) x)
  have h : lt (add c v) B := lt_succ.mpr (le_add_right ..)
  have hx : lt x B := lt_succ.mpr (le_add_left ..)
  have hz : lt (num 0) B := zero_lt_succ _
  exact ⟨B,tb_step (split_lt h).1 (split_lt h).2 hx hz hz hz (st _)⟩

private theorem combine (l : ∃ B, TB B x a u) (r : ∃ B, TB B y a w)
    (st : ∀ R : M → M → Prop, R x u → R y w → TStep R a c v x y u w) :
    ∃ B, TB B c a v := by
  obtain ⟨L,hl⟩ := l
  obtain ⟨R,hr⟩ := r
  let B := S (add (add c v) (add L R))
  have h : lt (add c v) B := lt_succ.mpr (le_add_right ..)
  have k : lt (add L R) B := lt_succ.mpr (le_add_left ..)
  have tl := tb_mono hl (le_of_lt (split_lt k).1)
  have tr := tb_mono hr (le_of_lt (split_lt k).2)
  exact ⟨B,tb_step (split_lt h).1 (split_lt h).2 tl.1 tr.1 tl.2.1 tr.2.1 (st _ tl tr)⟩

theorem largeTB (t : TermTotal x d) (h : Drops a d (num 0)) :
    ∃ v, Large (fun B => TB B x a v) := by
  obtain ⟨v,B,hv⟩ := t a h
  exact ⟨v,B,fun _ k => tb_mono hv (le_of_lt k)⟩

private theorem relation (l : TermTotal x d) (r : TermTotal y d)
    (step : ∀ B p q a v w : M, Atomic B p q a x y → TB B x a v → TB B y a w →
      lt c B → mark p c a) : FormTotal c d := by
  intro a ha
  obtain ⟨v,lv⟩ := largeTB l ha
  obtain ⟨w,rw'⟩ := largeTB r ha
  apply (((Large.bound c).both (Large.bound a)).both (lv.both rw')).map
  rintro B ⟨⟨hc,ha'⟩,hx,hy⟩
  refine ⟨hc,ha',fun p q cl => ?_⟩
  exact step B p q a v w ((cl a ha').2 x hx.1 y hy.1).1 hx hy hc

private theorem connect (l : FormTotal x d) (r : FormTotal y d)
    (step : ∀ B p q a : M, Binary B p q a x y → mark p x a → mark p y a →
      lt c B → mark p c a) : FormTotal c d := by
  intro a ha
  apply ((Large.bound c).both ((l a ha).both (r a ha))).map
  rintro B ⟨hc,hx,hy⟩
  refine ⟨hc,hx.2.1,fun p q cl => ?_⟩
  exact step B p q a ((cl a hx.2.1).2 x hx.1 y hy.1).2.1
    (hx.2.2 p q cl) (hy.2.2 p q cl) hc

private theorem quantifier (l : TermTotal x d) (r : FormTotal y (S d))
    (step : ∀ B p q a v : M, Binder B p q a x y → TB B x a v →
      (∀ i, lt i (S v) → lt (pair i a) B ∧ mark p y (pair i a)) →
      lt c B → mark p c a) : FormTotal c d := by
  intro a ha
  obtain ⟨v,hv⟩ := largeTB l ha
  have children := collect (S v) (fun i => Visible y (pair i a)) (childDef y a)
    (fun i => r _ (drops_next i ha))
  apply (((Large.bound c).both (Large.bound a)).both (hv.both children)).map
  rintro B ⟨⟨hc,ha'⟩,hx,allI⟩
  have hy := (allI _ (zero_lt_succ _)).1
  refine ⟨hc,ha',fun p q cl => ?_⟩
  exact step B p q a v ((cl a ha').2 x hx.1 y hy).2.2 hx
    (fun i hi => ⟨(allI i hi).2.1,(allI i hi).2.2 p q cl⟩) hc

theorem totals : Grammar.Rules (TermTotal (M := M)) FormTotal where
  zero := by
    intro i a _
    exact ⟨num 0,leaf (num 0) (fun _ => .inl ⟨rfl,rfl⟩)⟩
  var := by
    intro i j hj a ha
    obtain ⟨v,hv⟩ := get_of_drop ha hj
    exact ⟨v,leaf j (fun _ => .inr (.inl ⟨rfl,hv⟩))⟩
  succ := by
    intro i x h a ha
    obtain ⟨u,hu⟩ := h a ha
    exact ⟨S u,combine hu hu fun _ l _ => .inr (.inr ⟨l,.inl ⟨rfl,rfl⟩⟩)⟩
  add := by
    intro i x y h g a ha
    obtain ⟨u,hu⟩ := h a ha
    obtain ⟨v,hv⟩ := g a ha
    exact ⟨add u v,combine hu hv fun _ l r =>
      .inr (.inr ⟨l,.inr ⟨r,.inl ⟨rfl,rfl⟩⟩⟩)⟩
  mul := by
    intro i x y h g a ha
    obtain ⟨u,hu⟩ := h a ha
    obtain ⟨v,hv⟩ := g a ha
    exact ⟨mul u v,combine hu hv fun _ l r =>
      .inr (.inr ⟨l,.inr ⟨r,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)⟩
  pow := by
    intro i x y h g a ha
    obtain ⟨u,hu⟩ := h a ha
    obtain ⟨v,hv⟩ := g a ha
    exact ⟨pow u v,combine hu hv fun _ l r =>
      .inr (.inr ⟨l,.inr ⟨r,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)⟩
  bot := by
    intro i a _
    apply ((Large.bound (node 10 (num 0) (num 0))).both (Large.bound a)).map
    rintro B ⟨hc,ha⟩
    exact ⟨hc,ha,fun _ _ cl => ((cl a ha).1 hc).1⟩
  eq := fun _ _ _ l r => relation l r fun _ _ _ _ v w h f g k => ((h v w f g).1 k).1
  ltF := fun _ _ _ l r => relation l r fun _ _ _ _ v w h f g k => ((h v w f g).2 k).1
  imp := fun _ _ _ l r => connect l r fun _ _ _ _ h f g k => ((h f g).1 k).1
  conj := fun _ _ _ l r => connect l r fun _ _ _ _ h f g k => ((h f g).2 k).1
  all := fun _ _ _ l r => quantifier l r fun _ _ _ _ v h f g k => ((h v f g).1 k).1
  ex := fun _ _ _ l r => quantifier l r fun _ _ _ _ v h f g k => ((h v f g).2 k).1

theorem visibleOfFormed {b l t m : M} (h : Formed b l) (hb : b = pair t m) :
    FormTotal m (add l t) := by
  obtain ⟨t',m',eq,f⟩ := Grammar.formed_induction h termTotalDef formTotalDef totals
  obtain ⟨e,g⟩ := pair_inj (eq.symm.trans hb)
  rw [e,g] at f
  exact f

#check visibleOfFormed
#print axioms visibleOfFormed
end LTF.F.Live
