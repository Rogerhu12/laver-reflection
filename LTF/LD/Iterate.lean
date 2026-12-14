import LTF.L1.Back
import LTF.LD.Last

/-! The graph of the alternating numeral program is an intersection of
closed tables. For each one, transfer its marks to a Horn invariant
through the requested time, including nonstandard indices. -/
namespace LTF.LD
set_option maxRecDepth 4096
open Laver.Arith (Proof Term Form)
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B.Internal
open LTF.B.Internal.Replay
open LTF.B.Raw.ZACode (nextPair pairAt)

section
variable {M : Type} [Ops M] {a f : B.Raw.A} {x y z : M}

private theorem introTail (h : Runs a x (pair y z)) : Runs a.tl x z := by
  unfold Runs
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,B.Raw.proj,Bool.false_eq_true,↓reduceIte,satUnion,
    sat_ex,sat_and,satGraph,sat,valPair,val_lift,val]
  exact ⟨pair y z,h,.inr ⟨y,rfl⟩⟩

private theorem introComp (h : Runs a x y) (j : Runs f y z) : Runs (.comp f a) x z := by
  unfold Runs
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,sat_ex,sat_and,satGraph,val_lift,val]
  exact ⟨y,h,j⟩

private theorem leAt {n : Nat} (ρ : Fin n → M) (u v : Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

private theorem introHead (h : Runs a x (pair y z)) : Runs a.hd x y := by
  unfold Runs
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindOne,B.Raw.proj,↓reduceIte,satUnion,sat_ex,sat_and,
    satGraph,sat,valPair,val_lift,val]
  exact ⟨pair y z,h,.inr ⟨z,rfl⟩⟩

private theorem introPair (h : Runs a x y) (j : Runs f x z) :
    Runs (.pair a f) x (pair y z) := by
  unfold Runs
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,sat_ex,sat_and,satGraph,sat,
    valPair,val_lift,val]
  exact ⟨y,h,z,j,rfl⟩

private theorem introLit {i : Nat} : Runs (.lit i) x (num i) := rfl

private def pack (v : Nat) (x y : M) :=
  one 2 (pair (num 4) (pair (num v)
    (pair (pair (num 3) (pair x (pair (one 2 y) (num 0)))) (num 0))))

private theorem introPack (v : Nat) (h : Runs a x y) (j : Runs f x z) :
    Runs (B.Raw.ZACode.packA v a f) x (pack v y z) := by
  exact introPair introLit (introPair
    (introPair introLit (introPair introLit (introPair
      (introPair introLit (introPair h (introPair
        (introPair introLit (introPair j introLit)) introLit))) introLit))) introLit)

private theorem nextPairIntro (a b : M) :
    Runs nextPair (pair a b)
      (pair (pack 1 b (num (B.succAt 1 0).code)) (pack 0 a (num (B.succAt 0 1).code))) :=
  introPair (introPack 1 (introTail (a := .id) (y := a) rfl) introLit)
    (introPack 0 (introHead (a := .id) (z := b) rfl) introLit)

variable [IsPA M]

private theorem iterIntro {k y : M}
    (h : ∀ s, A.Model.mark s (num 0) (num (pairAt 0)) →
      (∀ i, (∃ t, k = add i t) → ∀ z w, A.Model.mark s i z →
        Runs nextPair z w → A.Model.mark s (S i) w) → A.Model.mark s k y) :
    Runs (.iter nextPair (.lit (pairAt 0)) .id) k y := by
  unfold Runs B.Raw.A.iter
  rw [B.Raw.A.graph]
  simp only [B.Raw.bindTwo,B.Raw.bindOne,B.Raw.recGraph,B.Raw.closed,B.Raw.rule,
    B.Raw.advance,B.Raw.mark,B.Raw.stepArg,satBit,leAt,sat_and,sat_ex,sat,
    satGraph,valNext,valPair,val_lift,val]
  refine ⟨num (pairAt 0), rfl, k, rfl, ?_⟩
  rintro s ⟨hz,hs⟩
  apply h s hz
  intro i hi z w hm hr
  have tail : Runs B.Raw.A.id.tl.tl (pair k (pair i z)) z :=
    introTail (y := i) (introTail (a := .id) (y := k) (z := pair i z) rfl)
  exact hs i hi z w hm (introComp tail hr)

end

/-- A proof record can never encode a simultaneous numeral ticket. -/
private def recordHead (c : Clause) : Prop := ∃ z, c.head = pairT (.num 0) z

private theorem planRecords {u : Bool} {p : B.Plan} {a : B.X} (h : B.Typed u p a) :
    ∀ c ∈ library p a, recordHead c := by
  induction h with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | h | h
    · exact ⟨_, rfl⟩
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library, List.mem_cons] at hc
    rcases hc with rfl | h
    · exact ⟨_, rfl⟩
    · exact i _ h
  | _ =>
    simp only [library,List.forall_mem_singleton]
    exact ⟨_, rfl⟩

private theorem numberOrigins {c : Clause} (hc : c ∈ fixedRules) :
    c = seedNum ∨ c = stepNum ∨ recordHead c := by
  simp only [fixedRules,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)
  · exact .inr (.inr (planRecords (B.stepBlock 0 (by decide)).typed _ h))
  · exact .inr (.inr (planRecords (B.stepBlock 1 (by decide)).typed _ h))
  · exact .inr (.inr (planRecords (B.condBlock B.embedding B.sigmaHat).typed _ h))

variable {M : Type} [Ops M] {k s : M}

/-- Fix one test table of the recursion graph. A ticket only has to be
interpreted through the requested time. Its two components are kept together. -/
private def respects (k s t : M) : Prop :=
  ∀ i a b, t = three 1 i a b → (∃ w, k = add i w) → A.Model.mark s i (pair a b)

private theorem respectsDef (k s : M) : Definable (respects k s) := by
  unfold respects three A.Model.mark A.Model.bit pair S
  definable

variable [IsPA M]

private theorem atTicket (i a b : M)
    (h : (∃ w, k = add i w) → A.Model.mark s i (pair a b)) :
    respects k s (three 1 i a b) := by
  intro j x y e
  obtain ⟨rfl,e'⟩ := pair_inj (pair_inj e).2
  obtain ⟨rfl,e''⟩ := pair_inj e'
  obtain ⟨rfl,_⟩ := pair_inj e''
  exact h

private theorem noTicket {c : Clause} (h : recordHead c) (ρ : Fin c.arity → M) :
    respects k s (val ρ c.head) := by
  obtain ⟨z,hz⟩ := h
  intro i a b e
  rw [hz,valPair] at e
  exact (oneNe (pair_inj e.symm).1).elim

private theorem respectedRules
    (hz : A.Model.mark s (num 0) (num (pairAt 0)))
    (hs : ∀ i, (∃ t, k = add i t) → ∀ z w,
      A.Model.mark s i z → Runs nextPair z w → A.Model.mark s (S i) w)
    (c : Clause) (hc : c ∈ fixedRules) (ρ : Fin c.arity → M)
    (hl : respects k s (val ρ c.lhs)) (_ : respects k s (val ρ c.rhs)) :
    respects k s (val ρ c.head) := by
  rcases numberOrigins hc with rfl|rfl|h
  · refine atTicket (num 0) (num (B.nm 0 0).code) (num (B.nm 0 1).code) (fun _ => ?_)
    rw [← numCons]
    exact hz
  · change Fin 3 → M at ρ
    refine atTicket (S (ρ 0)) (pack 1 (ρ 2) (num (B.succAt 1 0).code))
        (pack 0 (ρ 1) (num (B.succAt 0 1).code)) ?_
    rintro ⟨t,ht⟩
    have hi : ∃ t, k = add (ρ 0) t := ⟨S t, by rw [add_succ, ← succ_add, ← ht]⟩
    exact hs (ρ 0) hi _ _ (hl (ρ 0) (ρ 1) (ρ 2) rfl hi) (nextPairIntro _ _)
  · exact noTicket h ρ

theorem iterate : Proof [L1.Back.ticketAt] L1.Back.numerals := by
  apply I.consequence
  intro M _ _ ρ ctx
  have hp : sat ρ L1.Back.ticketAt := ctx _ (.head _)
  rw [L1.Back.numerals,satGraph,valPair]
  apply iterIntro
  intro s hz hs
  have hz' : respects (ρ 2) s (num 0) := by
    intro i x y h
    exact (nonzero _ _ h.symm).elim
  have out := forceInvariant (respectsDef (ρ 2) s) hz' (respectedRules hz hs) ρ
    (ticket (.var 2) (.var 1) (.var 0)) hp
  exact out (ρ 2) (ρ 1) (ρ 0) rfl ⟨num 0,(add_zero _).symm⟩

private theorem tickPair {k z w : M}
    (h : Runs (.iter nextPair (.lit (pairAt 0)) .id) k z) (hstep : Runs nextPair z w) :
    Runs (.iter nextPair (.lit (pairAt 0)) .id) (S k) w := by
  apply iterIntro
  intro s hz hs
  obtain ⟨d,hd,v,hv,hrec⟩ := runPrim h
  rw [runLit hd,runId hv] at hrec
  refine hs k ⟨num 1,rfl⟩ z w ?_ hstep
  refine hrec s ⟨hz,?_⟩
  rintro i ⟨t,ht⟩ a b hm hr
  obtain ⟨u,hu,hu'⟩ := runComp hr
  have eu : u = a := tlOf (fun _ hh => sndOf hh) hu
  rw [eu] at hu'
  exact hs i ⟨S t,by rw [add_succ,ht]⟩ a b hm hu'

omit [IsPA M] in
private theorem conclude {k a b : M}
    (h : Runs (.iter nextPair (.lit (pairAt 0)) .id) k (pair a b)) :
    Runs (B.Raw.instanceCode B.embedding) k (pack 0 a (num B.embedding.body.code)) :=
  introPack 0 (introHead h) introLit

theorem single : Proof [L1.Back.ordinary,L1.Back.numerals]
    L1.Back.equation.lift.lift.lift := by
  apply I.consequence
  intro M _ _ ρ ctx
  have e : sat ρ L1.Back.ordinary := ctx _ (.head _)
  rw [L1.Back.ordinary,sat_and] at e
  have h : sat ρ L1.Back.numerals := ctx _ (.tail _ (.head _))
  rw [L1.Back.numerals,satGraph,valPair] at h
  change ρ 5 = ρ 2 ∧ ρ 3 = pack 0 (ρ 1) (num B.embedding.body.code) at e
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,L1.Back.equation,satGraph]
  change Runs (B.Raw.instanceCode B.embedding) (ρ 5) (ρ 3)
  rw [e.1,e.2]
  exact conclude h

private def even (x : M) := pack 1 x (num (B.succAt 1 0).code)
private def odd (x : M) := pack 0 x (num (B.succAt 0 1).code)

theorem offset : Proof [L1.Back.extra,L1.Back.numerals]
    L1.Back.equation.lift.lift.lift := by
  apply I.consequence
  intro M _ _ ρ ctx
  have eqs : sat ρ L1.Back.extra := ctx _ (.head _)
  have h : sat ρ L1.Back.numerals := ctx _ (.tail _ (.head _))
  rw [L1.Back.numerals,satGraph,valPair] at h
  simp only [L1.Back.extra,sat_and] at eqs
  change ρ 5 = add (S (ρ 2)) (num 2) ∧
    ρ 3 = pack 0 (even (odd (even (ρ 0)))) (num B.embedding.body.code) at eqs
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,L1.Back.equation,satGraph]
  change Runs (B.Raw.instanceCode B.embedding) (ρ 5) (ρ 3)
  rw [eqs.1,eqs.2,numeral 1,add_succ]
  have h1 := tickPair h (nextPairIntro _ _)
  have h2 := tickPair h1 (nextPairIntro _ _)
  have h3 := tickPair h2 (nextPairIntro _ _)
  exact conclude h3

end LTF.LD
