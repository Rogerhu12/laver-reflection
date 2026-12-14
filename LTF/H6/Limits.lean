import LTF.H6.Omega

/-! Two limit ordinals in the same interpretation as the actual
T04 list, T05 natural-number test and T08 omega witness. -/
namespace LTF.H6.Limits
open Laver.Arith LTF.A.Model
open Names (ord domain mem boundary)
variable {M : Type} [Ops M] [IsPA M] {i k h : M}

def closed (x : Obj h) := ∀ z, rel z x → ∀ y, rel y z → rel y x
def ordinal (x : Obj h) := closed x ∧ (∀ z, rel z x → closed z) ∧
  ∀ u v, rel u x ∧ rel v x → (rel u v ∨ u = v) ∨ rel v u
def limit (x : Obj h) := ordinal x ∧ (¬ ∀ z, ¬ rel z x) ∧
  ∀ u, rel u x → ∃ v, rel v x ∧ rel u v

theorem closedAt (x : Obj h) (e : x.val = ord i k) : closed x := by
  intro z d y p
  change mem _ x.val at d ⊢
  rw [e] at d ⊢
  exact Names.transOrd d p

theorem ordinalAt (x : Obj h) (e : x.val = ord i k) : ordinal x := by
  refine ⟨closedAt x e,?_,?_⟩
  · intro z d
    change mem _ x.val at d
    rw [e,Names.mem_ord] at d
    obtain ⟨u,v,q,_⟩ := d
    exact closedAt z q
  · rintro u v ⟨a,b⟩
    change mem u.val x.val at a
    change mem v.val x.val at b
    rw [e,Names.mem_ord] at a b
    obtain ⟨j,l,eu,_⟩ := a
    obtain ⟨s,t,ev,_⟩ := b
    have cmp := Names.lex j l s t
    rw [← eu,← ev] at cmp
    rcases cmp with eq|p|p
    · exact .inl (.inr (Subtype.ext eq))
    · exact .inl (.inl p)
    · exact .inr p

theorem limitAt (x : Obj h) (e : x.val = ord i (num 0)) (hi : lt (num 0) i) :
    limit x := by
  refine ⟨ordinalAt x e,?_,?_⟩
  · intro n
    apply n (Omega.numeral h (num 0))
    change mem (ord (num 0) (num 0)) x.val
    rw [e,Names.comparable]
    exact .inl hi
  · intro z d
    change mem z.val x.val at d
    rw [e,Names.mem_ord] at d
    obtain ⟨j,k,q,b⟩ := d
    have ltji := b.resolve_right (fun f => not_lt_zero _ f.2)
    have p : mem (ord j (S k)) x.val := by
      rw [e,Names.comparable]
      exact .inl ltji
    refine ⟨⟨_,Names.initial x.property p⟩,p,?_⟩
    change mem z.val (ord j (S k))
    rw [q,Names.comparable]
    exact .inr ⟨rfl,lt_succ_self _⟩

/-- Keep the exact negation and implication encoding of B. -/
def written (x : Obj h) :=
  ¬ ((¬ (closed x → ¬ (¬ ((∀ z, rel z x → closed z) →
    ¬ (∀ u v, ¬ (rel u x → ¬ rel v x) → (¬ (¬ rel u v → u = v) → rel v u)))))) →
    ¬ (¬ ((¬ ∀ z, ¬ rel z x) → ¬ (∀ u, rel u x →
      ¬ ∀ v, ¬ (¬ (rel v x → ¬ rel u v))))))

theorem encode (x : Obj h) (e : limit x) : written x := by
  obtain ⟨⟨c,d,cmp⟩,nonempty,bigger⟩ := e
  intro bad
  apply bad
  · intro f
    apply f c
    intro g
    apply g d
    intro u v both neg
    have a : rel u x := Classical.byContradiction (fun m => both (fun w _ => m w))
    have b : rel v x := Classical.byContradiction (fun m => both (fun _ => m))
    rcases cmp u v ⟨a,b⟩ with (r|q)|r
    · exact (neg (fun t => (t r).elim)).elim
    · exact (neg (fun _ => q)).elim
    · exact r
  · intro f
    apply f nonempty
    intro u a g
    obtain ⟨v,b,c⟩ := bigger u a
    exact g v (fun k => k b c)

theorem left (θ : Nat → Obj h) (e : (θ 1).val = ord i (num 0)) (hi : lt (num 0) i) :
    B.Fm.Holds rel θ (B.EmbeddingFormula.limit 1 (m := 6)).body :=
  encode _ (limitAt _ e hi)

theorem right (θ : Nat → Obj h) (e : (θ 2).val = ord i (num 0)) (hi : lt (num 0) i) :
    B.Fm.Holds rel θ (B.EmbeddingFormula.limit 2 (m := 6)).body :=
  encode _ (limitAt _ e hi)

#print axioms left
#print axioms right
end LTF.H6.Limits
