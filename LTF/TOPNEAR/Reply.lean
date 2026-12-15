import LTF.TOPNEAR.Price

/-! A record retains an absolute sign, a failed parameter test, or
a signed Tarski witness. Each alternative persists on the same row. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

def Reply (U N : M → M → Prop) (a z i q e : M) :=
  U (quant i q) e ∨
  (∃ j x, Lookup e j x ∧ N token (entry x z)) ∨
  (U token (entry a z) ∧ ∀ f, Change e i a f → N q f)

def Event (U N : M → M → Prop) (a : M) :=
  ∀ z i q e, Key z → a = price z i q e → Reply U N a z i q e

theorem Reply.map {U N U' N' : M → M → Prop} (r : Reply U N a z i q e)
    (old : U (quant i q) e → U' (quant i q) e)
    (omitAt : ∀ j x, Lookup e j x → N token (entry x z) → N' token (entry x z))
    (here : U token (entry a z) → U' token (entry a z))
    (miss : ∀ f, Change e i a f → N q f → N' q f) :
    Reply U' N' a z i q e := by
  rcases r with t | ⟨j,x,l,t⟩ | ⟨t,bad⟩
  · exact .inl (old t)
  · exact .inr (.inl ⟨j,x,l,omitAt j x l t⟩)
  exact .inr (.inr ⟨here t,fun f h => miss f h (bad f h)⟩)

theorem Event.map {U N U' N' : M → M → Prop} (r : Event U N a)
    (pos : ∀ q e, U q e → U' q e) (neg : ∀ q e, N q e → N' q e) :
    Event U' N' a := by
  intro z i q e t b
  exact (r z i q e t b).map (pos _ _) (fun _ _ _ => neg _ _)
    (pos _ _) (fun _ _ => neg _ _)

def win (v : M) (hi : lt d H) (w : Site c.series (finite g p) d) (q e : M) :=
  (verdict c g p v hi q).pos (atEnv e w.point)

def lose (v : M) (hi : lt d H) (w : Site c.series (finite g p) d) (q e : M) :=
  (verdict c g p v hi q).neg (atEnv e w.point)

noncomputable def post (c : Chain T h H l X) (g : Graded P raw rank s)
    (p : Env.Finite P b) (v : M) (hi : lt d H) (a : M) :
    Test (fieldFrame c.series (finite g p) d) where
  holds w := Event (win v hi w) (lose v hi w) a
  stable path r := Event.map r
    (fun q e => (verdict c g p v hi q).pos.stable (atStep e (Pinned.Step.forget path)))
    (fun q e => (verdict c g p v hi q).neg.stable (atStep e (Pinned.Step.forget path)))
  cov move r := Event.map r
    (fun q e => (verdict c g p v hi q).pos.cov (atMove e (Pinned.Move.forget move)))
    (fun q e => (verdict c g p v hi q).neg.cov (atMove e (Pinned.Move.forget move)))

theorem skip (v : M) (hi : lt d H) (h : ∀ x, a ≠ pair (num 5) x) :
    post c g p v hi a w := by
  intro z i q e _ r
  exact (h _ r).elim

#print axioms post
end LTF.TOPJOIN.Near
