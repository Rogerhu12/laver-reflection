import LTF.TOP3.ExactTrial

/-! T3-R. The zeroth scheme row is the least checked singleton of its
kind, including at nonstandard indices. Use the two alternating internal
numeral codes, rather than an external induction on the instance number. -/
namespace LTF.TOP3.High
open LTF.A.Model LTF.B.HeadCheck LTF.I.References LTF.TOP3.Retape
open LTF.B.Internal LTF.B.Internal.Replay
open LTF.B.Raw.ZACode (nextPair pairAt)
open Laver.Arith (Term)
variable {M : Type} [Ops M] {a f : B.Raw.A} {x y z : M}

private theorem leAt {n : Nat} (ρ : Fin n → M) (u v : Term n) :
    sat ρ (B.Order.le u v) ↔ ∃ t, val ρ v = add (val ρ u) t := by
  simp only [B.Order.le,sat_ex,sat,val_lift,val]
  rfl

private theorem introLit {i : Nat} : Runs (.lit i) x (num i) := rfl

private def pack (v : Nat) (x y : M) :=
  one 2 (pair (num 4) (pair (num v)
    (pair (pair (num 3) (pair x (pair (one 2 y) (num 0)))) (num 0))))

private theorem introPack (v : Nat) (h : Runs a x y) (j : Runs f x z) :
    Runs (B.Raw.ZACode.packA v a f) x (pack v y z) := by
  exact pairRuns introLit (pairRuns
    (pairRuns introLit (pairRuns introLit (pairRuns
      (pairRuns introLit (pairRuns h (pairRuns
        (pairRuns introLit (pairRuns j introLit)) introLit))) introLit))) introLit)

private theorem nextPairIntro (a b : M) :
    Runs nextPair (pair a b)
      (pair (pack 1 b (num (B.succAt 1 0).code)) (pack 0 a (num (B.succAt 0 1).code))) :=
  pairRuns (introPack 1 (tlRuns (f := .id) (y := a) rfl) introLit)
    (introPack 0 (hdRuns (f := .id) (z := b) rfl) introLit)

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
    tlRuns (y := i) (tlRuns (f := .id) (y := k) (z := pair i z) rfl)
  exact hs i hi z w hm (compRuns tail hr)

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
  introPack 0 (hdRuns h) introLit


private theorem pairMono {a b c d : M} (h : le a b) (g : le c d) :
    le (pair a c) (pair b d) := by
  apply le_trans (mul_le_mul_right (pow_le_pow_two h) _)
  apply mul_le_mul_left
  rcases mul_le_mul_left g (num 2) with e|e
  · exact le_of_lt (succ_lt_succ e)
  · exact .inr (congrArg S e)

private theorem oneMono (k : Nat) {a b : M} (h : le a b) : le (one k a) (one k b) :=
  pairMono (le_refl _) (pairMono h (le_refl _))

private theorem packMono (v : Nat) {a b : M} (h : le a b) (w : M) :
    le (pack v a w) (pack v b w) :=
  oneMono 2 (pairMono (le_refl _) (pairMono (le_refl _)
    (pairMono (pairMono (le_refl _) (pairMono h (le_refl _))) (le_refl _))))

private theorem packLarger (v : Nat) (a w : M) : le a (pack v a w) := by
  unfold pack one
  apply le_of_lt
  exact lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans
    (fst_lt_pair _ _) (snd_lt_pair _ _)) (fst_lt_pair _ _)) (snd_lt_pair _ _))
      (snd_lt_pair _ _)) (fst_lt_pair _ _)) (snd_lt_pair _ _)

private theorem baseOrder :
    le (num (B.nm 0 0).code : M) (num (B.nm 0 1).code) := by
  simp only [B.nm,B.emptyAt,show (0:Nat) ≠ 7 by decide,show (1:Nat) ≠ 7 by decide,if_false,
    B.Fm.code,B.node,B.encList,id_eq,numCons]
  repeat' first | exact le_refl _ | exact le_of_lt zero_lt_one | apply pairMono

private theorem start :
    Runs (.iter nextPair (.lit (pairAt 0)) .id) (num 0 : M)
      (pair (num (B.nm 0 0).code) (num (B.nm 0 1).code)) := by
  rw [← numCons]
  exact iterIntro (fun _ hz _ => hz)

private theorem bothFloor (m : M) :
    ∃ a b, Runs (.iter nextPair (.lit (pairAt 0)) .id) m (pair a b) ∧
      le (num (B.nm 0 0).code) a ∧ le (num (B.nm 0 0).code) b := by
  let P := fun k : M => ∃ a b, Runs (.iter nextPair (.lit (pairAt 0)) .id) k (pair a b) ∧
    le (num (B.nm 0 0).code) a ∧ le (num (B.nm 0 0).code) b
  have dr := runsDef (M := M) (.iter nextPair (.lit (pairAt 0)) .id)
  have dp : Definable P := by
    unfold P le pair S
    definable
  change P m
  apply induction_on m dp
  · exact ⟨_,_,start,le_refl _,baseOrder⟩
  rintro k ⟨a,b,h,ha,hb⟩
  exact ⟨_,_,tickPair h (nextPairIntro a b),le_trans hb (packLarger ..),
    le_trans ha (packLarger ..)⟩

private theorem codeFloor {m u : M} (ok : Runs (B.Raw.instanceCode B.embedding) m u) :
    le (num (ground 0).code) u := by
  obtain ⟨a,b,h,ha,_⟩ := bothFloor m
  let f := B.Raw.instanceCode B.embedding
  have root : Runs f (num 0 : M) (num (ground 0).code) :=
    (satGraph Fin.elim0 f (.num 0) (.num (ground 0).code)).mp
      (sound (f.ground (x := 0) (y := (ground 0).code)
        (B.Raw.instanceCode_run B.embedding 0)) _)
  rw [runsUnique root (conclude start),runsUnique ok (conclude h)]
  exact packMono _ ha _

theorem zeroLeast {m c : M} (ok : Checked (single m c) c) :
    le (zrow M) (single m c) := by
  let ρ : Fin 8 → M := ext m (ext (single m c) (fun _ => num 0))
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := by
    simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat]
    exact ⟨c,num 0,rfl⟩
  have lower := codeFloor (codeAt ρ tag (c := c) ok)
  exact pairMono (pairMono (le_refl _) (pairMono lower
    (pairMono (oneMono 0 (oneMono 8 (zero_le _))) (le_refl _)))) (le_refl _)

#print axioms zeroLeast
end LTF.TOP3.High
