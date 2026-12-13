import LTF.B.Replay
import LTF.B.OutputLift

namespace LTF.B.Internal.Replay
open Laver.Arith X
variable {n : Nat} {cs : List Clause} {Γ : Context n}

/-- A ground checked proof record may be reused in a finite rule set. -/
def ground (a : Term 0) : Clause := ⟨0, .num 0, .num 0, a⟩

theorem ground_valid {t : Theory} {a : Term 0} (h : auth t (a.eval empty)) :
    Horn.Sound (auth t) (ground a) := by
  intro ρ _ _
  have e : ρ = empty := funext fun i => Fin.elim0 i
  subst ρ
  exact h

def startClause (v : Nat) := ground ((prior v).sub (Trace.first machine))

theorem start_sound (e : Unary) (v : Nat) (hv : v ≤ 1) :
    Horn.Sound (auth (.te e)) (startClause v) := by
  refine ground_valid ?_
  rw [Term.eval_sub]
  change auth _ ((prior v).eval (Circuit.state 0))
  exact auth_of_codes (Circuit.old_codes 0 v hv)
    (expr_eval (Circuit.regs_codes 0) (imp (num v) (natAt v)))
    (lift_check e (inv_all 1 v hv))

def extra (e : Unary) : Clause :=
  ⟨9,numbers,.num 0, verified (Circuit.schemeT e) (expr Circuit.regs (two e))⟩

private theorem extra_valid (e : Unary) (ρ : Env 9)
    (h : auth (.te e) (numbers.eval ρ)) :
    auth (.te e) ((verified (Circuit.schemeT e) (expr Circuit.regs (two e))).eval ρ) := by
  have he := num_codes ρ (.te e) h
  have ho : (expr Circuit.regs (two e)).eval ρ = (instanceAt e (ρ 0+1+2)).code :=
    by rw [expr_eval he, eval_two]
  have hp : (Circuit.schemeT e).Codes ρ (onlyAxiom e (ρ 0+1))
      (instanceAt e (ρ 0+1+2)) := by
    refine codes_singleT (O := .scheme (ρ 0+1+2)) ?_ ho
    rw [eval_nodeT]
    rfl
  exact auth_of_codes hp ho (scheme_two e (ρ 0+1))

theorem extra_sound (e : Unary) : Horn.Sound (auth (.te e)) (extra e) :=
  fun ρ h _ => extra_valid e ρ h

def zeroClause (c : UpperInput) := ground (Circuit.zero c).packed

theorem zero_sound (c : UpperInput) : Horn.Sound (auth TE) (zeroClause c) := by
  refine ground_valid ?_
  rw [RecT.eval_packed,(Circuit.zero_codes c).eval_eq]
  exact Or.inr (Or.inl ((recordOk_record TE _ _).trans (generate_correct c 0)))

def updateRules (i : Nat) (h : i ≤ 1) :=
  library (stepBlock i h).plan (imp (nxt i) (natAt i))
def lastRules (c : UpperInput) :=
  library (endBlock c).plan (imp (two embedding) (goal sigmaHat))

/-- A finite subcalculus, including the two initial records, one ground
zero case, numeral formation, the scheme, logical patterns and inference. -/
def catalogue (c : UpperInput) :=
  zeroClause c :: seedNum :: stepNum :: startClause 0 :: startClause 1 ::
    extra embedding :: modus :: (updateRules 0 (by decide) ++
      (updateRules 1 (by decide) ++ lastRules c))

theorem valid (c : UpperInput) : Valid embedding (catalogue c) := by
  intro r h
  simp only [catalogue, List.mem_cons, List.mem_append] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact zero_sound c
  · exact seedNum_sound _
  · exact stepNum_sound _
  · exact start_sound _ _ (by decide)
  · exact start_sound _ _ (by decide)
  · exact extra_sound _
  · exact modus_sound (auth_fields _)
  · exact library_sound embedding (stepBlock 0 (by decide)).typed _ h
  · exact library_sound embedding (stepBlock 1 (by decide)).typed _ h
  · exact library_sound embedding (endBlock c).typed _ h

def live (cs : List Clause) (i : Term n) (v : Vec 9 n) :=
  Form.and (Trace.reach machine i v)
    (.and (Horn.prov cs (numbers.sub v))
      (.and (Horn.prov cs ((prior 0).sub v)) (Horn.prov cs ((prior 1).sub v))))

def safe (cs : List Clause) : Rel 9 where
  atV := live cs
  subst σ i v := by
    simp only [live,Form.and,Form.sub,Trace.sub_reach,Horn.sub_prov,seqTerm]
    rfl

theorem ground_rule {a : Term 0} (h : ground a ∈ cs) :
    PA (Horn.prov cs a) := by
  have p : PA (Horn.prov cs (a.sub (ids 0))) :=
    Horn.fire h (ids 0) (Horn.zero _) (Horn.zero _)
  rw [tId] at p
  exact p

theorem start_rule {i : Nat} (h : startClause i ∈ cs) :
    Proof (n := 0) [] (Horn.prov cs ((prior i).sub (Trace.first machine))) :=
  ground_rule h

private theorem num_vec (a b c d e f g h i : Nat) :
    numbers.sub (fun j => Term.num (n := 0) (Circuit.vec9 a b c d e f g h i j)) =
      ticket (.num a) (.num b) (.num c) := rfl

theorem initial_numbers : numbers.sub (n := 9) (m := 0) (Trace.first machine) =
    ticket (.num 0) (.num (nm 0 0).code) (.num (nm 0 1).code) :=
  num_vec 0 (nm 0 0).code (nm 0 1).code
    (tapeCode (registers 1).even) (width (registers 1).even) (registers 1).even.length
    (tapeCode (registers 1).odd) (width (registers 1).odd) (registers 1).odd.length

theorem init (c : UpperInput) :
    PA ((safe (catalogue c)).atV (.num 0) (Trace.first machine)) := by
  refine .pair (Trace.seed machine) (.pair ?_ (.pair ?_ ?_))
  · rw [initial_numbers]
    exact seedNum_rule (.tail _ (.head _))
  · exact start_rule (.tail _ (.tail _ (.tail _ (.head _))))
  · exact start_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem oldProof (i : Term n) (v : Vec 9 n) (h : Proof Γ (live cs i v))
    (j : Nat) (hj : j ≤ 1) : Proof Γ (Horn.prov cs ((prior j).sub v)) := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · exact h.snd.snd.fst
  · exact h.snd.snd.snd

theorem nextProof (i : Term n) (v : Vec 9 n) (h : Proof Γ (live cs i v))
    (j : Nat) (hj : j ≤ 1) (inc : ∀ r ∈ updateRules j hj, r ∈ cs) :
    Proof Γ (Horn.prov cs ((prior j).sub (Trace.step machine v))) := by
  have a := replay (stepBlock j hj).typed v h.snd.fst (oldProof i v h) inc
  have eqn : (prior j).sub Circuit.step =
      read (stepBlock j hj).plan (imp (nxt j) (natAt j)) := by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  rw [← eqn,seqTerm] at a
  exact a

theorem advance (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [(safe (catalogue c)).atV i v]
      ((safe (catalogue c)).atV (next i) (Trace.step machine v)) := by
  let cs := catalogue c
  let h := Proof.here (live cs i v) []
  refine .pair ((Proof.intro (Trace.advance machine i v)).closed.mp h.fst)
    (.pair ?_ (.pair ?_ ?_))
  · have nt := stepNum_rule (cs := cs) (.tail _ (.tail _ (.head _)))
      (v 0) (v 1) (v 2) h.snd.fst
    have e : numbers.sub Circuit.step =
        ticket (next (.var 0)) (Circuit.num 0) (Circuit.num 1) := rfl
    change Proof _ (Horn.prov _ (numbers.sub (seqS Circuit.step v)))
    rw [← seqTerm, e]
    exact nt
  · refine nextProof i v h 0 (by decide) ?_
    intro r hr
    simp only [cs,catalogue,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hr)))))))
  · refine nextProof i v h 1 (by decide) ?_
    intro r hr
    simp only [cs,catalogue,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hr))))))))

theorem total (c : UpperInput) : PA (safe (catalogue c)).total :=
  invariant machine _ (init c) (advance c)

end LTF.B.Internal.Replay
