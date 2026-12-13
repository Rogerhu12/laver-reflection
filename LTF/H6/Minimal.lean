import LTF.H6.Separator

/-! A minimal element in every nonempty bottom row. The arithmetic
least label need not work, since one ordinal block precedes the next
even at very large offsets. Use lexicographic minima on ordinal members
and ordinary minima on rows without ordinal members. -/
namespace LTF.H6.Minimal
open LTF.A.Model
open LTF.H6.Names (ord domain mem)
variable {M : Type} [Ops M] [IsPA M] {a : M}

omit [IsPA M] in
private theorem firstDef {R : M → M → Prop} (dr : Definable₂ R) (a : M) :
    Definable (fun i => ∃ k, R (ord i k) a) := by
  unfold ord pair S
  definable

omit [IsPA M] in
private theorem nextDef {R : M → M → Prop} (dr : Definable₂ R) (i a : M) :
    Definable (fun k => R (ord i k) a) := by
  unfold ord pair S
  definable

theorem ordinal (ha : ∃ i k, mem (ord i k) a) :
    ∃ x, mem x a ∧ ∀ z, mem z x → ¬ mem z a := by
  obtain ⟨s,g⟩ := ha
  obtain ⟨i,⟨t,ht⟩,hi⟩ := Names.least (firstDef FiniteGraph.memDef a) s g
  obtain ⟨k,hk,minimal⟩ := Names.least (nextDef FiniteGraph.memDef i a) t ht
  refine ⟨_,hk,fun z c b => ?_⟩
  obtain ⟨u,v,rfl,d⟩ := Names.mem_ord.mp c
  rcases d with l|⟨rfl,l⟩
  · exact hi u l ⟨v,b⟩
  · exact minimal v l b

theorem minimal (da : domain a (num 0)) (ne : ∃ x, mem x a) :
    ∃ x, mem x a ∧ ∀ z, mem z x → ¬ mem z a := by
  by_cases g : ∃ i k, mem (ord i k) a
  · exact ordinal g
  obtain ⟨y,d⟩ := ne
  have dm := FiniteGraph.memDef (M := M)
  have dp : Definable (fun x => mem x a) := by definable
  obtain ⟨x,hx,l⟩ := Names.least dp y d
  have dx := Names.initial da hx
  rcases Separator.shape dx with f|⟨i,k,rfl,_⟩
  · exact ⟨x,hx,fun z c => l z (Separator.member_lt dx f c)⟩
  · exact (g ⟨i,k,hx⟩).elim

theorem pick {e j a : M} (i y : M) (ha : Diagonal.Lookup e j a)
    (da : Names.domain a (num 0)) (ne : ∃ x, Names.mem x a) :
    ∃ x, Names.domain x (num 0) ∧ Choice.chart Tower.selector i y e x ∧
      Names.mem x a ∧ ∀ z, Names.mem z x → ¬ Names.mem z a := by
  have give (x : M) (m : mem x a) (l : lt x (S (S (add e y)))) :
      Choice.chart Tower.selector i y e x :=
    (Tower.eligible ..).mpr ⟨lt_trans l (Tower.lt_lim _),
      fun h _ => Names.mono (Names.initial da m) (zero_le h)⟩
  rcases Separator.shape da with f|⟨s,t,rfl,_⟩
  · obtain ⟨x,b,d⟩ := minimal da ne
    exact ⟨x,Names.initial da b,give x b
      (lt_trans (Separator.member_lt da f b) (Scope.smallLabel y ha)),b,d⟩
  · obtain ⟨x,b⟩ := ne
    have z := Names.ordinalHasZero b
    have eq : ord (num 0) (num 0) = (num 1 : M) :=
      (Names.numeral_label _).trans (B.HeadCheck.numCons 0 0).symm
    have sm : lt (ord (num 0) (num 0)) (S (S (add e y))) := by
      rw [eq,numeral 0]
      exact succ_lt_succ (zero_lt_succ _)
    exact ⟨_,Names.initial da z,give _ z sm,z,fun u h => (Names.zeroEmpty u h).elim⟩

#print axioms pick
end LTF.H6.Minimal
