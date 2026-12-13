import LTF.H6.ReadBound

/-! Collect the whole definable family of sets whose members have
bounded codes. The bound is on the members, not on the sets. -/
namespace LTF.H6.FiniteGraph
open LTF.A.Model
open LTF.H6.Names (ord domain mem)
variable {M : Type} [Ops M] [IsPA M] {h x y n : M} {Q : M → Prop}

theorem finiteOfBound (dx : domain x h) (b : ∀ z, mem z x → lt z n) :
    FiniteName x := by
  rcases Names.inspect dx with ⟨i,k,e,_⟩|⟨j,e,_⟩|⟨s,e,_,_⟩|⟨j,e,_⟩
  · subst x
    have eq : i = num 0 := Names.bounded_pred (s := n) (k := k)
      (fun z p => b z (Names.mem_ord.mpr p))
    exact .inl ⟨k,by rw [eq]⟩
  · subst x
    have g := b _ (Names.mem_bound.mpr (Names.finite_dom n j))
    exact (lt_asymm g (snd_lt_pair _ _)).elim
  · exact .inr ⟨s,e⟩
  · subst x
    obtain ⟨p,g,t⟩ := Names.graph_unbounded j n
    exact (lt_asymm (b p g) t).elim

theorem lessOfFinite (dx : domain x h) (f : FiniteName x) (d : mem y x) : lt y x :=
  finite_lt (w := ⟨x,dx⟩) (y := ⟨y,Names.initial dx d⟩) f d

theorem inside {c : M} (dc : Names.closedCert h c) (dq : Definable Q)
    (b : ∀ z, Q z → bit c z) :
    ∃ f, domain f h ∧ FiniteName f ∧ ∀ z, mem z f ↔ Q z := by
  obtain ⟨f,d,e⟩ := restrict dc dq
  refine ⟨f,d,finiteOfBound (n := c) d (fun z hz => Names.bit_lt ((e z).mp hz).1),?_⟩
  exact fun z => (e z).trans ⟨And.right,fun q => ⟨b z q,q⟩⟩

theorem boundedSet (dq : Definable Q)
    (b : ∀ z, Q z → lt z n) (d : ∀ z, Q z → domain z h) :
    ∃ f, domain f h ∧ FiniteName f ∧ ∀ z, mem z f ↔ Q z := by
  let P := fun i w : M => Q i → w = i
  have dp : Definable₂ P := by unfold P; definable
  have ok (i) (_ : lt i n) : ∃ w, domain w h ∧ P i w := by
    by_cases a : Q i
    · exact ⟨i,d i a,fun _ => rfl⟩
    · exact ⟨_,Names.finite_dom (num 0) h,fun g => (a g).elim⟩
  obtain ⟨c,dc,hit⟩ := collect h n dp ok
  apply inside dc dq
  intro z q
  obtain ⟨w,t,p⟩ := hit z (b z q)
  exact p q ▸ t

def Codes (h n i x : M) :=
  ∀ z, mem z x ↔ lt z n ∧ domain z h ∧ bit i z

omit [IsPA M] in
private theorem codesAux (D R : M → M → Prop) (h n : M)
    (dd : Definable₂ D) (dr : Definable₂ R) :
    Definable₂ (fun i x => ∀ z, R z x ↔ lt z n ∧ D z h ∧ bit i z) := by
  unfold bit pair S
  definable

omit [IsPA M] in
theorem codesDef (h n : M) : Definable₂ (Codes h n) :=
  codesAux domain mem h n domainDef memDef

theorem codedSet (h n i : M) : ∃ x, domain x h ∧ Codes h n i x := by
  have dd := domainDef (M := M)
  have dq : Definable (fun z => lt z n ∧ domain z h ∧ bit i z) := by
    unfold bit pair S
    definable
  obtain ⟨x,d,_,t⟩ := boundedSet dq (fun z b => b.1) (fun z b => b.2.1)
  exact ⟨x,d,t⟩

theorem boundedFamily (dq : Definable Q) (d : ∀ z, Q z → domain z h)
    (b : ∀ z, Q z → ∀ u, mem u z → lt u n) :
    ∃ f, domain f h ∧ FiniteName f ∧ ∀ z, mem z f ↔ Q z := by
  obtain ⟨c,dc,hit⟩ := collect h (pow (num 2) n) (codesDef h n)
    (fun i _ => codedSet h n i)
  apply inside dc dq
  intro z q
  have dm := memDef (M := M)
  have dp : Definable (fun u => mem u z) := by definable
  obtain ⟨i,l,e⟩ := comprehension dp n
  obtain ⟨w,t,p⟩ := hit i l
  have same : w = z := by
    apply Names.extensional (h := h) ⟨c,t,dc⟩ (d z q)
    intro u
    rw [p u]
    exact ⟨fun a => (e u a.1).mp a.2.2,fun a =>
      ⟨b z q u a,Names.initial (d z q) a,(e u (b z q u a)).mpr a⟩⟩
  exact same ▸ t

omit [IsPA M] in
private theorem subsetDef (D R : M → M → Prop) (h x : M)
    (dd : Definable₂ D) (dr : Definable₂ R) :
    Definable (fun z => D z h ∧ ∀ u, R u z → R u x) := by
  definable

theorem power (dx : domain x h) (f : FiniteName x) :
    ∃ y, domain y h ∧ FiniteName y ∧ ∀ z, mem z y ↔
      domain z h ∧ ∀ u, mem u z → mem u x := by
  exact boundedFamily (n := x) (subsetDef domain mem h x domainDef memDef)
    (fun _ d => d.1) (fun _ d u a => lessOfFinite dx f (d.2 u a))

#print axioms boundedFamily
#print axioms power
end LTF.H6.FiniteGraph
