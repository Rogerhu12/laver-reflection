import LTF.I.ReferenceHorn

/-! All three branches, with the actual conclusion and every premise kept. -/
namespace LTF.I.References
open Laver.Arith (Term Form Proof)
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.B.Internal
open LTF.B.Internal.Replay
variable {M : Type} [Ops M] {n : Nat}

def joinTape (u s p : M) := add u (mul s p)
def modusTape (p u s k a b : M) :=
  row b (three 1 k (num 0) a) (joinTape u s p)

def Cert (d w l q : M) := Proved fixedRules (recCode d w l q)

def lineEntry (q r : M) := pair (num 0) (pair q (pair r (num 0)))
def shift (z w : M) := mul (pow (num 2) (S z)) w

inductive Detailed : M → M → M → M → Prop where
  | ground (p : Tape) (a : Fm) (ok : check .zf p a = true) :
      Detailed (num (tapeCode p) : M) (num (width p)) (num p.length) (num a.code)
  | ax (q o : M) :
      Detailed (row q (one 0 o) (num 0)) (shift (lineEntry q (one 0 o)) (num 1))
        (S (num 0)) q
  | gen (p w l x a : M) (hp : Cert p w l a) :
      Detailed (row (allCode x a) (three 2 (num 0) x a) p)
        (shift (lineEntry (allCode x a) (three 2 (num 0) x a)) w) (S l) (allCode x a)
  | mp (p w l u s k a b : M)
      (hp : Cert p w l (impCode a b)) (hu : Cert u s k a) :
      Detailed (modusTape p u s k a b)
        (shift (lineEntry b (three 1 k (num 0) a)) (mul s w)) (S (add k l)) b

def Family (d q : M) := ∃ w l, Detailed d w l q

inductive Mixed : M → M → Prop where
  | splice (p w l u s k v t i a b q : M)
      (hp : Cert p w l (impCode a (impCode b q)))
      (hu : Runs (Raw.verify embedding) (pair u a) (num 1))
      (hs : Runs Raw.meta u (pair s k)) (hv : Cert v t i b) :
      Mixed (modusTape (modusTape p u s k a (impCode b q)) v t i b q) q

private def Shape (x : M) : Prop :=
  ∀ d w l q : M, x = recCode d w l q → Detailed d w l q

private def Gives (K : Type) [Ops K] (c : Clause) : Prop :=
  ∀ ρ : Fin c.arity → K, Proved fixedRules (val ρ c.lhs) →
    Proved fixedRules (val ρ c.rhs) → Shape (val ρ c.head)

variable [IsPA M]

private theorem verifiedShape (ρ : Fin n → M) (p : RecT n) (a : Term n)
    (ht : Detailed (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a)) : Shape (val ρ (verified p a)) := by
  intro d w l q h
  change recCode (val ρ p.tape) (val ρ p.span) (val ρ p.len) (val ρ a) = recCode d w l q at h
  have e := pair_inj (pair_inj h).2
  have f := pair_inj e.2
  have g := pair_inj f.2
  have eq := (pair_inj g.2).1
  rw [← e.1,← f.1,← g.1,← eq]
  exact ht

omit [IsPA M] in
private theorem checkedTape {p : Tape} {a : Fm} (h : check .zf p a = true) :
    Detailed (num (tapeCode p) : M) (num (width p)) (num p.length) (num a.code) := by
  exact Detailed.ground p a h

private theorem startGives (v : Nat) (hv : v ≤ 1) : Gives M (startClause v) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  have e : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
  subst ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := expr Circuit.regs (X.imp (X.num v) (X.natAt v))
  change Shape (val (M := M) Fin.elim0 ((verified (Circuit.old v) a).sub σ))
  rw [sub_verified]
  refine verifiedShape (M := M) Fin.elim0 ((Circuit.old v).sub σ) (a.sub σ) ?_
  have eq : val (M := M) Fin.elim0 (a.sub σ) = num (Fm.imp (nm 1 v) (X.natFm v)).code := by
    have h : val (M := M) Fin.elim0 (a.sub σ) = num ((a.sub σ).eval Laver.Arith.empty) :=
      sound (A.Outer.norm (a.sub σ)) Fin.elim0
    rw [h,Term.eval_sub]
    exact congrArg num (expr_eval (Circuit.regs_codes 0) (X.imp (X.num v) (X.natAt v)))
  rw [eq]
  have ht := checkedTape (M := M) (inv_all 1 v hv)
  have casesV : v = 0 ∨ v = 1 := by omega
  rcases casesV with rfl|rfl <;> exact ht

private theorem modusGives : Gives M modus := by
  intro ρ hp hu
  change Fin 8 → M at ρ
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, nodeT 3 [.var 6, .var 7]⟩
  let u : RecT 8 := ⟨.var 3, .var 4, .var 5, .var 6⟩
  exact verifiedShape ρ (mpT p u (.var 6) (.var 7)) (.var 7)
    (Detailed.mp (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) hp hu)

private theorem genGives (x : Nat) : Gives M («generalize» x) := by
  intro ρ hp _
  change Fin 4 → M at ρ
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let a : Term 4 := nodeT 4 [.num x, .var 3]
  exact verifiedShape ρ (genT x (.var 3) p) a
    (Detailed.gen (ρ 0) (ρ 1) (ρ 2) (num x) (ρ 3) hp)

private theorem rigid (ρ : Fin 9 → M) {a : X} (h : a.rigid = true) :
    val ρ (expr Circuit.regs a) = num (a.eval 0).code := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg _ ih | all _ _ ih =>
    simp only [expr,X.eval,Fm.code,nodeT,listT,B.node,encList,id_eq,numCons,valPair,val,ih h]
  | imp _ _ i j =>
    rw [X.rigid, Bool.and_eq_true] at h
    simp only [expr,X.eval,Fm.code,nodeT,listT,B.node,encList,id_eq,numCons,valPair,val,i h.1,j h.2]

private theorem leafGives (p : B.Plan) (a : X)
    (ht : ∀ ρ : Fin 9 → M, Detailed (val ρ (emit Circuit.regs p).tape)
      (val ρ (emit Circuit.regs p).span) (val ρ (emit Circuit.regs p).len)
      (val ρ (expr Circuit.regs a))) : Gives M (leaf p a) :=
  fun ρ _ _ => verifiedShape ρ (emit Circuit.regs p) (expr Circuit.regs a) (ht ρ)

omit [IsPA M] in
private theorem logicTape (ρ : Fin n → M) (o a : Term n) :
    Detailed (val ρ (singleT o a).tape) (val ρ (singleT o a).span)
      (val ρ (singleT o a).len) (val ρ a) :=
  Detailed.ax (val ρ a) (val ρ o)

private theorem libraryGives {u : Bool} {p : B.Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, Gives M c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact modusGives
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library, List.mem_cons] at hc
    rcases hc with rfl|h
    · exact genGives x
    · exact i _ h
  | const h f =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    rw [rigid ρ f]
    exact checkedTape h
  | _ =>
    simp only [library, List.forall_mem_singleton]
    apply leafGives
    intro ρ
    rw [emit]
    exact logicTape ρ _ _

private theorem ticketShape (ρ : Fin n → M) (i a b : Term n) :
    Shape (val ρ (ticket i a b)) := by
  intro d w l q h
  change pair (num 1) (val ρ (listT [i,a,b])) = recCode d w l q at h
  exact (oneNe (pair_inj h).1).elim

private theorem directGives (e : Unary) : Gives M (direct e) := by
  intro ρ _ _
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num e.body.code)
  exact verifiedShape ρ (singleT (nodeT 8 [.var 0]) a) a
    (Detailed.ax (val ρ a) (val ρ (nodeT 8 [.var 0])))

private theorem extraGives (e : Unary) : Gives M (extra e) := by
  intro ρ _ _
  change Fin 9 → M at ρ
  let a := expr Circuit.regs (X.two e)
  exact verifiedShape ρ (Circuit.schemeT e) a
    (Detailed.ax (val ρ a) (one 8 (add (add (ρ 0) (num 1)) (num 2))))

private theorem fixedGives (c : Clause) (hc : c ∈ fixedRules) : Gives M c := by
  simp only [fixedRules, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact directGives _
  · intro ρ _ _
    exact ticketShape ρ (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code)
  · intro ρ _ _
    change Fin 3 → M at ρ
    exact ticketShape ρ (Laver.Arith.next (.var 0))
      (packT 1 (.var 2) (.num (succAt 1 0).code))
      (packT 0 (.var 1) (.num (succAt 0 1).code))
  · exact startGives 0 (by decide)
  · exact startGives 1 (by decide)
  · exact extraGives _
  · exact modusGives
  · exact libraryGives (stepBlock 0 (by decide)).typed _ h
  · exact libraryGives (stepBlock 1 (by decide)).typed _ h
  · exact libraryGives (condBlock embedding sigmaHat).typed _ h

theorem fixedFamilyAt (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (accepts fixedRules d q)) : Family (val ρ d) (val ρ q) := by
  obtain ⟨w,l,c,hc,γ,e,h₁,h₂⟩ := fixedInversion ρ d q h
  exact ⟨w,l,fixedGives c hc γ h₁ h₂ _ w l _ e⟩

theorem detailed {d w l q : M} (h : Cert d w l q) : Detailed d w l q := by
  have hn : recCode d w l q ≠ num 0 := nonzero _ _
  obtain ⟨c,hc,γ,e,h₁,h₂⟩ :=
    splitHorn (ext (recCode d w l q) Fin.elim0) fixedRules (.var 0) hn h
  exact fixedGives c hc γ h₁ h₂ d w l q e

omit [IsPA M] in
private theorem blockFamily (ρ : Fin n → M) (d q : Term n) (w : Vec 14 n)
    (h : sat ρ (Splice.block fixedRules d q w)) : Mixed (val ρ d) (val ρ q) := by
  unfold Splice.block Splice.body at h
  simp only [sat_and,Raw.checked,satGraph,satProved,sat] at h
  obtain ⟨hp,⟨hu,hs⟩,hv,he⟩ := h
  rw [he]
  exact Mixed.splice (val ρ (w 0)) (val ρ (w 1)) (val ρ (w 2))
    (val ρ (w 4)) (val ρ (w 5)) (val ρ (w 6))
    (val ρ (w 8)) (val ρ (w 9)) (val ρ (w 10))
    (val ρ (w 12)) (val ρ (w 13)) (val ρ q) hp hu hs hv

omit [IsPA M] in
theorem spliceFamilyAt (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ (splice fixedRules d q)) : Mixed (val ρ d) (val ρ q) := by
  unfold splice at h
  obtain ⟨η,up,hb⟩ := bindEx ρ 14 _ h
  rw [← up d,← up q]
  exact blockFamily η _ _ _ hb

def Fixed (d q : M) := sat (ext d (ext q Fin.elim0))
  (accepts fixedRules (.var 0) (.var 1))

def Spliced (d q : M) := sat (ext d (ext q Fin.elim0))
  (splice fixedRules (.var 0) (.var 1))

theorem fixedFamily {d q : M} (h : Fixed d q) : Family d q :=
  fixedFamilyAt (ext d (ext q Fin.elim0)) (.var 0) (.var 1) h

omit [IsPA M] in
theorem spliceFamily {d q : M} (h : Spliced d q) : Mixed d q :=
  spliceFamilyAt (ext d (ext q Fin.elim0)) (.var 0) (.var 1) h

theorem checkedFamily {d q : M} (h : Checked d q) :
    Runs (Raw.verify embedding) (pair d q) (num 1) ∨ Family d q ∨ Mixed d q := by
  unfold Checked B.prfTE at h
  rw [prfAt,satUnion,satUnion] at h
  rcases h with hs|hf|hp
  · rw [satGraph,valPair] at hs
    exact .inl hs
  · exact .inr (.inl (fixedFamily hf))
  · exact .inr (.inr (spliceFamily hp))

end LTF.I.References
