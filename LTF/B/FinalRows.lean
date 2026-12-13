import LTF.B.Target

/-!
# The last two rows of the generated tape in PA

The proof number and conclusion are retained. The inner witnesses are the
two numeral graphs at k and the tape to the left of the last application
of MP. Its length and width do not occur in the resulting tape number.
The right input is a single row, so MP refers to distances 1 and 0.
-/
namespace LTF.B
open Laver.Arith Internal Internal.Replay
variable {n m : Nat} {Γ : Context n}

namespace Last

def succ0 (b : Term n) := packT 1 b (.num (succAt 1 0).code)
def succ1 (a : Term n) := packT 0 a (.num (succAt 0 1).code)
def twice0 (a : Term n) := succ0 (succ1 a)
def twice1 (b : Term n) := succ1 (succ0 b)
def index (k : Term n) := Term.add k (.num 2)

theorem plusTwo (k : Term n) : Proof Γ (.eq (next (next k)) (index k)) :=
  Order.chainEq (Order.assoc k (.num 1) (.num 1))
    (Order.addEq (.refl _) (Order.flipEq (.base (.numeral 1))))

theorem advance (k a b : Term n) (h : Proof Γ (Horn.prov fixedRules (ticket k a b))) :
    Proof Γ (Horn.prov fixedRules (ticket (index k) (twice0 a) (twice1 b))) := by
  have hs : stepNum ∈ fixedRules := .tail _ (.tail _ (.head _))
  exact Target.retime _ _ _ _ (plusTwo k)
    (stepNum_rule hs _ _ _ (stepNum_rule hs k a b h))

def row (k a : Term n) := singleT (nodeT 8 [index k]) (schemeGoal (twice0 a))

/-- Only the tape field of the left argument is used by the tape projection. -/
def attach (k a p q : Term n) : Term n :=
  (mpT ⟨p, .num 0, .num 0, .num 0⟩ (row k a) (schemeGoal (twice0 a)) q).tape

theorem attach_eq (k a p q : Term n) :
    attach k a p q =
      pairT (nodeT 0 [q, nodeT 1 [next (.num 0), .num 0, schemeGoal (twice0 a)]])
        (.add (schemeTape (index k) (twice0 a)) (.mul (row k a).span p)) := rfl

def matrix (k r q a b p : Term n) : Form n :=
  .and (Target.matrix sigmaHat k q a b)
    (.and (Horn.prov fixedRules (ticket (index k) (twice0 a) (twice1 b)))
      (.and (prfAt (schemeTape (index k) (twice0 a)) (schemeGoal (twice0 a)))
        (.eq r (attach k a p q))))

def left (k r q a b : Term n) : Form n :=
  .ex (matrix k.lift r.lift q.lift a.lift b.lift (.var 0))

def second (k r q a : Term n) : Form n :=
  .ex (left k.lift r.lift q.lift a.lift (.var 0))

def layout (k r q : Term n) : Form n :=
  .ex (second k.lift r.lift q.lift (.var 0))

theorem sub_matrix (s : Sub n m) (k r q a b p : Term n) :
    (matrix k r q a b p).sub s =
      matrix (k.sub s) (r.sub s) (q.sub s) (a.sub s) (b.sub s) (p.sub s) := by
  simp only [matrix, Form.and, Form.sub, Target.sub_matrix, Horn.sub_prov, sub_ticket,
    sub_prfAt]
  rfl

theorem sub_left (s : Sub n m) (k r q a b : Term n) :
    (left k r q a b).sub s = left (k.sub s) (r.sub s) (q.sub s) (a.sub s) (b.sub s) := by
  simp only [left,Form.ex,Form.sub,sub_matrix,up_term]
  rfl

theorem sub_second (s : Sub n m) (k r q a : Term n) :
    (second k r q a).sub s = second (k.sub s) (r.sub s) (q.sub s) (a.sub s) := by
  simp only [second,Form.ex,Form.sub,sub_left,up_term]
  rfl

theorem sub_layout (s : Sub n m) (k r q : Term n) :
    (layout k r q).sub s = layout (k.sub s) (r.sub s) (q.sub s) := by
  simp only [layout,Form.ex,Form.sub,sub_second,up_term]
  rfl

theorem introduce (k r q a b p : Term n)
    (h : Proof Γ (Horn.prov fixedRules (ticket k a b)))
    (ht : Proof Γ (.eq q (packT 0 a (.num sigmaHat.body.code))))
    (hr : Proof Γ (.eq r (attach k a p q))) :
    Proof Γ (layout k r q) := by
  refine Proof.exI a ?_
  rw [Form.inst,sub_second,plug_term,plug_term,plug_term]
  change Proof Γ (second k r q a)
  refine Proof.exI b ?_
  rw [Form.inst,sub_left,plug_term,plug_term,plug_term,plug_term]
  change Proof Γ (left k r q a b)
  refine Proof.exI p ?_
  rw [Form.inst,sub_matrix,plug_term,plug_term,plug_term,plug_term,plug_term]
  have h' := advance k a b h
  exact .pair (.pair h ht) (.pair h' (.pair (scheme_intro _ _ _ h') hr))

theorem nm_two (k : Nat) : nm (k + 2) 0 =
    pack 1 (pack 0 (nm k 0) (succAt 0 1)) (succAt 1 0) := rfl

private theorem nest (ρ : Env n) (a : Term n) (x y z : Fm) (ha : a.eval ρ = x.code) :
    (packT 1 (packT 0 a (.num y.code)) (.num z.code)).eval ρ =
      (pack 1 (pack 0 x y) z).code := by
  simp only [eval_packT,Term.eval,ha,pack_code]

theorem twice_eval (ρ : Env n) (a : Term n) (k : Nat) (ha : a.eval ρ = (nm k 0).code) :
    (twice0 a).eval ρ = (nm (k+2) 0).code := by
  rw [nm_two]
  exact nest ρ a _ _ _ ha

theorem pack_eval (ρ : Env n) (a : Term n) (k : Nat) (e : Unary)
    (ha : a.eval ρ = (nm k 0).code) :
    (packT 0 a (.num e.body.code)).eval ρ = (instanceAt e k).code := by
  simp only [eval_packT,Term.eval,ha,instanceAt,pack_code]

theorem row_codes (ρ : Env n) (k a : Term n) (ha : a.eval ρ = (nm (k.eval ρ) 0).code) :
    (row k a).Codes ρ (onlyAxiom embedding (k.eval ρ)) (instanceAt embedding (k.eval ρ + 2)) := by
  apply codes_singleT (O := .scheme (k.eval ρ + 2))
  · rw [eval_nodeT]
    rfl
  · exact pack_eval ρ _ _ embedding (twice_eval ρ _ _ ha)

theorem attach_eval (ρ : Env n) (k a q : Term n) (p : Tape)
    (ha : a.eval ρ = (nm (k.eval ρ) 0).code) (hq : q.eval ρ = sigmaCode (k.eval ρ)) :
    (attach k a (.num (tapeCode p)) q).eval ρ =
      tapeCode (applyMP p (onlyAxiom embedding (k.eval ρ))
        (instanceAt embedding (k.eval ρ + 2)) (instanceAt sigmaHat (k.eval ρ))) := by
  have h := row_codes ρ k a ha
  exact (codes_mpT (RecT.codes_lit ρ p _) h h.2.2.2 hq).1

private theorem close (t : Term 0) {x : Nat} (h : t.eval empty = x) :
    PA (.eq (.num x) t) := by
  have g := Raw.ground_eq (Γ := []) t (ids 0)
  rw [tId,h] at g
  exact Order.flipEq g

theorem ground_layout (c : UpperInput) (k : Nat)
    (h : PA (Horn.prov fixedRules
      (ticket (.num k) (.num (nm k 0).code) (.num (nm k 1).code)))) :
    PA (layout (.num k) (.num (d c k)) (.num (sigmaCode k))) := by
  have e : (attach (.num k) (.num (nm k 0).code) (.num (tapeCode (reduction c k)))
      (.num (sigmaCode k))).eval empty = d c k :=
    attach_eval empty (.num k) (.num (nm k 0).code) (.num (sigmaCode k))
      (reduction c k) rfl rfl
  have s := pack_eval empty (.num (nm k 0).code) k sigmaHat rfl
  exact introduce _ _ _ _ _ _ h (close _ s) (close _ e)

theorem zero (c : UpperInput) :
    PA (layout (.num 0) (.num (d c 0)) (.num (sigmaCode 0))) :=
  ground_layout c 0 (seedNum_rule (.tail _ (.head _)))

theorem successor (c : UpperInput) (i : Term n) (v : Vec 9 n) :
    Proof [Target.synced.atV i v] (layout (next i)
      ((Circuit.output c).tape.sub v) ((Circuit.output c).out.sub v)) := by
  let r := (Circuit.output c).tape.sub v
  let q := (Circuit.output c).out.sub v
  have h := Proof.here (Target.synced.atV i v) []
  have rep := Proof.replace (layout (.var 0) r.lift q.lift) (Order.nextEq h.snd)
  simp only [Form.inst,sub_layout,plug_term] at rep
  apply rep
  have ht := stepNum_rule (cs := fixedRules) (.tail _ (.tail _ (.head _)))
    (v 0) (v 1) (v 2) h.fst.snd.fst
  exact introduce (next (v 0)) r q (succ0 (v 2)) (succ1 (v 1))
    ((Circuit.reduceT c).tape.sub v) ht (.refl _) (.refl _)

end Last

def withLast : OutRel where
  atO k r q := .and (Last.layout k r q) (prfAt r q)
  subst s k r q := by simp only [Form.and,Form.sub,Last.sub_layout,sub_prfAt]

/-- The same proof number is verified and decomposed into its last MP,
the literal right-hand scheme row and the remaining left tape. -/
theorem finalRows_PA (c : UpperInput) : PA (withLast.certified c) := by
  refine output_transport c Target.synced withLast Target.total
    (.pair (Last.zero c) (prf_num (generator_nat c 0))) Target.reach ?_
  intro n i v
  exact .pair (Last.successor c i v)
    ((Proof.intro (check_successor c i v)).closed.mp (.fst (.here _ _)))

end LTF.B
