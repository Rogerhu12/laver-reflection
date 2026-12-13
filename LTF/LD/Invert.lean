import LTF.LD.Clean

/-! The matching origin and the conclusion are projected from the
same last firing. Both issuing rules carry a provable ticket. -/
namespace LTF.LD
open Laver.Arith (Term Form Proof)
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.B
open LTF.B.Internal
open LTF.B.Internal.Replay
open LTF.L1.Back (ticketCases ticketAt ordinary)
open LTF.F.Internal (skip)

variable {M : Type} [Ops M]

private theorem fixedAtom (η : Fin 8 → M) (h : sat η L1.ZFStep.fixedLane) :
    ∃ w l, Holds fixedRules (recCode (η 1) w l (η 0)) := by
  change sat η (.ex (.ex (Horn.prov fixedRules
    (nodeT 0 [.var 3,.var 1,.var 0,.var 2])))) at h
  rw [sat_ex] at h
  obtain ⟨w,h⟩ := h
  obtain ⟨l,hl⟩ := (sat_ex ..).mp h
  rw [satHolds] at hl
  exact ⟨w,l,hl⟩

private def Issues (ρ : Fin 10 → M) (q p w l : M) (c : Clause) : Prop :=
  ∀ γ : Fin c.arity → M,
    val γ c.head = recCode (row q (one 0 (one 8 (ρ 2))) p) w l (ρ 0) →
    Holds fixedRules (val γ c.lhs) → q = ρ 0 ∧ sat ρ ticketCases

private theorem skipSafe (ρ : Fin 10 → M) (q p w l : M) {c : Clause}
    (h : SafeHead M c) : Issues ρ q p w l c := by
  intro γ e _
  exact (h γ _ _ _ _ e q (ρ 2) p rfl).elim

variable [IsPA M]

private theorem projections {q p m w l c d u v k : M}
    (e : recCode (row d (one 0 (one 8 k)) (num 0)) u v d =
      recCode (row q (one 0 (one 8 m)) p) w l c) :
    m = k ∧ c = d ∧ q = d := by
  have tail := (pair_inj e).2
  have tape := (pair_inj tail).1
  have rule := (pair_inj (pair_inj (pair_inj (pair_inj tape).1).2).2).1
  have tag := (pair_inj (pair_inj rule).2).1
  exact ⟨(pair_inj (pair_inj tag).2).1.symm,
    (pair_inj (pair_inj (pair_inj (pair_inj tail).2).2).2).1.symm,
    (pair_inj (pair_inj (pair_inj tape).1).2).1.symm⟩

private theorem singleIssue (ρ : Fin 10 → M) (q p w l : M) :
    Issues ρ q p w l (direct embedding) := by
  intro γ e ht
  change Fin 3 → M at γ
  let a : Term 3 := packT 0 (.var 1) (.num embedding.body.code)
  let t := singleT (nodeT 8 [.var 0]) a
  have eq := projections (d := val γ a) (k := γ 0) (u := val γ t.span)
    (v := val γ t.len) (q := q) (m := ρ 2) (p := p) (w := w) (l := l) (c := ρ 0) e
  refine ⟨eq.2.2.trans eq.2.1.symm,?_⟩
  simp only [ticketCases,sat_ex,sat_and]
  refine ⟨γ 0,γ 1,γ 2,?_,?_⟩
  · rw [ticketAt,satHolds]
    exact ht
  · rw [sat,sat]
    intro no
    apply False.elim
    apply no
    rw [ordinary,sat_and]
    exact ⟨eq.1,eq.2.1⟩

private theorem offsetIssue (ρ : Fin 10 → M) (q p w l : M) :
    Issues ρ q p w l (extra embedding) := by
  intro γ e ht
  change Fin 9 → M at γ
  let a := expr Circuit.regs (X.two embedding)
  let t := Circuit.schemeT embedding
  have eq := projections (d := val γ a) (k := add (add (γ 0) (num 1)) (num 2))
    (u := val γ t.span) (v := val γ t.len) (q := q) (m := ρ 2) (p := p)
    (w := w) (l := l) (c := ρ 0) e
  refine ⟨eq.2.2.trans eq.2.1.symm,?_⟩
  simp only [ticketCases,sat_ex,sat_and]
  refine ⟨γ 0,γ 1,γ 2,?_,?_⟩
  · rw [ticketAt,satHolds]
    exact ht
  · rw [sat]
    intro _
    simp only [L1.Back.extra,sat_and]
    exact ⟨eq.1,eq.2.1⟩

private theorem ticketDistinct {n : Nat} (γ : Fin n → M) (i a b : Term n)
    (d w l q : M) (e : val γ (ticket i a b) = recCode d w l q) : False := by
  change pair (num 1) (val γ (listT [i,a,b])) = recCode d w l q at e
  exact oneNe (pair_inj e).1

private theorem issued (ρ : Fin 10 → M) (q p w l : M)
    (c : Clause) (hc : c ∈ fixedRules) : Issues ρ q p w l c := by
  simp only [fixedRules,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact singleIssue ρ q p w l
  · intro γ e _
    exact (ticketDistinct γ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
      _ _ _ _ e).elim
  · intro γ e _
    change Fin 3 → M at γ
    exact (ticketDistinct γ (Laver.Arith.next (.var 0))
      (packT 1 (.var 2) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code)) _ _ _ _ e).elim
  · exact skipSafe ρ q p w l (startSafe 0 (by decide))
  · exact skipSafe ρ q p w l (startSafe 1 (by decide))
  · exact offsetIssue ρ q p w l
  · exact skipSafe ρ q p w l modusSafe
  · exact skipSafe ρ q p w l (librarySafe (stepBlock 0 (by decide)).typed _ h)
  · exact skipSafe ρ q p w l (librarySafe (stepBlock 1 (by decide)).typed _ h)
  · exact skipSafe ρ q p w l (librarySafe (condBlock embedding sigmaHat).typed _ h)

theorem hornHead (ρ : Fin 10 → M) (q p : M)
    (e : ρ 3 = row q (one 0 (one 8 (ρ 2))) p) (h : sat ρ L1.Back.horn) :
    q = ρ 0 ∧ sat ρ ticketCases := by
  rw [L1.Back.horn,skip,sat_sub,skip,sat_sub] at h
  obtain ⟨w,l,hp⟩ := fixedAtom _ h
  change Holds fixedRules (recCode (ρ 3) w l (ρ 0)) at hp
  rw [e] at hp
  have hn : recCode (row q (one 0 (one 8 (ρ 2))) p) w l (ρ 0) ≠ num 0 :=
    nonzero _ _
  obtain ⟨c,hc,γ,head,prev,_⟩ := lastRule hn hp
  exact issued ρ q p w l c hc γ head prev

/-- D02b1 at the exact selected context, retaining both skipped slots. -/
theorem invert (r : I.Lines.Reading) :
    Proof (L1.Back.horn :: L1.Back.current r) L1.Back.ticketCases := by
  apply I.consequence
  intro M _ _ ρ ctx
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0) : Form 8).lift.lift :=
    ctx _ (.tail _ (.tail _ (.tail _ (.head _))))
  rw [Form.lift,sat_sub,Form.lift,sat_sub] at tag
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨q,p,e⟩ := tag
  change ρ 3 = row q (one 0 (one 8 (ρ 2))) p at e
  have h : sat ρ L1.Back.horn := ctx _ (.head _)
  exact (hornHead ρ q p e h).2

end LTF.LD
