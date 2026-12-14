import LTF.B.HornPA
import LTF.I.Translate
import LTF.H.Rows
import LTF.B.FromTape.Quantified

/-! In an arbitrary PA model the implementation's internal Horn
predicate is closed under the translation rules. All inputs (including
the assignments to rule variables) range over the model. -/
namespace LTF.B.FromTape.Translate
open LTF.A.Model
open Syntax (Formed)
open LTF.B.Internal
open LTF.I.Translate
open LTF.I.Program (T)

variable {M : Type} [Ops M]

def Derives (x : M) := sat (ext x Fin.elim0) (Horn.prov program (.var 0))

theorem sat_prov {n} (e : Fin n → M) (x : Laver.Arith.Term n) :
    sat e (Horn.prov program x) ↔ Derives (val e x) := by
  let σ : Laver.Arith.Sub 1 n := Fin.cases x Fin.elim0
  have g := sat_sub e σ (Horn.prov program (.var 0))
  rw [Horn.sub_prov] at g
  have h : (fun i => val e (σ i)) = ext (val e x) Fin.elim0 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [h] at g
  exact g

theorem derives_def : Definable (Derives (M := M)) := by
  refine ⟨[], fun ρ _ => ⟨Horn.prov program (.var 0), fun e => ?_⟩⟩
  exact sat_prov (A.Model.join ρ e) (.var 0)

section
variable [IsPA M]

private theorem fire (C : Clause) (h : C ∈ program) (v : Fin C.arity → M)
    (p : Derives (val v C.lhs)) (q : Derives (val v C.rhs)) : Derives (val v C.head) := by
  let Γ := [Horn.prov program C.rhs,Horn.prov program C.lhs]
  have f : Laver.Arith.Proof Γ (Horn.prov program C.head) := by
    have g := Horn.fire (Γ := Γ) h (ids C.arity)
    simp only [tId] at g
    exact g (.hyp (.tail _ (.head _))) (.hyp (.head _))
  have s := sound (.intro (.intro f)) v
  change sat v (Horn.prov program C.lhs) → sat v (Horn.prov program C.rhs) →
    sat v (Horn.prov program C.head) at s
  rw [sat_prov, sat_prov, sat_prov] at s
  exact s p q

private theorem base : Derives (num 0 : M) :=
  (sat_prov (Fin.elim0 : Fin 0 → M) (.num 0)).mp (sound (Horn.zero program) _)

private def assignment (a b c d e f g : M) : Fin 10 → M := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

private theorem run (i : Nat) (hi : i < program.length)
    (σ : Fin program[i].arity → M)
    (l : Derives (val σ program[i].lhs)) (r : Derives (val σ program[i].rhs)) :
    Derives (val σ program[i].head) :=
  fire _ (List.getElem_mem hi) σ l r

end

private theorem termOut (σ : Fin 10 → M) (a d j z p : T)
    (h : Derives (val σ (I.Translate.value a d j z p))) :
    Formed (val σ p) → ∃ q, Formed q ∧ Derives (H.pack 3 [val σ a,val σ d,val σ j,val σ z,q]) :=
  fun wf => ⟨val σ p,wf,h⟩

private theorem matrixOut (σ : Fin 10 → M) (a d p : T)
    (h : Derives (val σ (I.Translate.matrix a d p))) :
    Formed (val σ p) → ∃ q, Formed q ∧ Derives (H.pack 4 [val σ a,val σ d,q]) :=
  fun wf => ⟨val σ p,wf,h⟩

private theorem blockOut (σ : Fin 10 → M) (k a d p : T)
    (h : Derives (val σ (I.Translate.block k a d p))) :
    Formed (val σ p) → ∃ q, Formed q ∧ Derives (H.pack 5 [val σ k,val σ a,val σ d,q]) :=
  fun wf => ⟨val σ p,wf,h⟩

def Value (d t : M) := ∀ j z, ∃ p, Formed p ∧ Derives (H.pack 3 [t,d,j,z,p])
def Matrix (d a : M) := ∃ p, Formed p ∧ Derives (H.pack 4 [a,d,p])
def Block (d b : M) := ∃ k a p, b = pair k a ∧ Formed p ∧ Derives (H.pack 5 [k,a,d,p])

variable [IsPA M] {d a b : M}

theorem varValue (i l : M) (e : S (add i l) = d) :
    Value d (A.Model.node 0 i (num 0)) := by
  have eq : add l (S i) = d := by rw [add_succ, add_comm l i, e]
  rw [← eq]
  intro j z
  let σ := assignment i l j z (num 0) (num 0) (num 0)
  have h := run 0 (by decide) σ base base
  have out := termOut σ _ _ _ _ _ h
  exact out (Syntax.eqF (add l (num 3)) z)

theorem zeroValue (d : M) : Value d (A.Model.node 1 (num 0) (num 0)) := by
  intro j z
  let σ := assignment (num 0) (num 0) j z (num 0) (num 0) d
  have h := run 1 (by decide) σ base base
  have out := termOut σ _ _ _ _ _ h
  exact out ((Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) z) (Syntax.code (B.nm 0 0)))))

theorem succValue (ha : Value d a) : Value d (A.Model.node 2 a (num 0)) := by
  intro j z
  obtain ⟨p,wp,hp⟩ := ha (S j) (add j (num 3))
  let σ := assignment (num 0) (num 0) j z a p d
  have h := run 2 (by decide) σ hp base
  have out := termOut σ _ _ _ _ _ h
  exact out (Syntax.ex (add j (num 3)) (Syntax.conj wp (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add j (num 3))) (Syntax.ex (num 1) (Syntax.conj (Syntax.eqF (num 1) z) (Syntax.code (B.succAt 0 1))))))))

theorem addValue (ha : Value d a) (hb : Value d b) :
    Value d (A.Model.node 3 a b) := by
  intro j z
  obtain ⟨p,wp,hp⟩ := ha (S (S j)) (add j (num 3))
  obtain ⟨q,wq,hq⟩ := hb (S (S j)) (add (S j) (num 3))
  let σ := assignment a b d j z p q
  have h := run 3 (by decide) σ hp hq
  have out := termOut σ _ _ _ _ _ h
  exact out (Syntax.ex (add j (num 3)) (Syntax.ex (add (S j) (num 3))
    (Syntax.conj wp (Syntax.conj wq (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add j (num 3))) (Syntax.ex (num 1) (Syntax.conj (Syntax.eqF (num 1) (add (S j) (num 3))) (Syntax.ex (num 2) (Syntax.conj (Syntax.eqF (num 2) z) (Syntax.code (B.ArithGraph.addition (j := 3) 0 1 2).body)))))))))))

theorem mulValue (ha : Value d a) (hb : Value d b) :
    Value d (A.Model.node 4 a b) := by
  intro j z
  obtain ⟨p,wp,hp⟩ := ha (S (S j)) (add j (num 3))
  obtain ⟨q,wq,hq⟩ := hb (S (S j)) (add (S j) (num 3))
  let σ := assignment a b d j z p q
  have h := run 4 (by decide) σ hp hq
  have out := termOut σ _ _ _ _ _ h
  exact out (Syntax.ex (add j (num 3)) (Syntax.ex (add (S j) (num 3))
    (Syntax.conj wp (Syntax.conj wq (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add j (num 3))) (Syntax.ex (num 1) (Syntax.conj (Syntax.eqF (num 1) (add (S j) (num 3))) (Syntax.ex (num 2) (Syntax.conj (Syntax.eqF (num 2) z) (Syntax.code (B.ArithGraph.multiplication (j := 3) 0 1 2).body)))))))))))

theorem powValue (ha : Value d a) (hb : Value d b) :
    Value d (A.Model.node 5 a b) := by
  intro j z
  obtain ⟨p,wp,hp⟩ := ha (S (S j)) (add j (num 3))
  obtain ⟨q,wq,hq⟩ := hb (S (S j)) (add (S j) (num 3))
  let σ := assignment a b d j z p q
  have h := run 5 (by decide) σ hp hq
  have out := termOut σ _ _ _ _ _ h
  exact out (Syntax.ex (add j (num 3)) (Syntax.ex (add (S j) (num 3))
    (Syntax.conj wp (Syntax.conj wq (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add j (num 3))) (Syntax.ex (num 1) (Syntax.conj (Syntax.eqF (num 1) (add (S j) (num 3))) (Syntax.ex (num 2) (Syntax.conj (Syntax.eqF (num 2) z) (Syntax.code (B.ArithGraph.exponentiation (j := 3) 0 1 2).body)))))))))))

theorem eqMatrix (ha : Value d a) (hb : Value d b) :
    Matrix d (A.Model.node 6 a b) := by
  obtain ⟨p,wp,hp⟩ := ha (S (S d)) (add d (num 3))
  obtain ⟨q,wq,hq⟩ := hb (S (S d)) (add (S d) (num 3))
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 6 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.ex (add d (num 3)) (Syntax.ex (add (S d) (num 3))
    (Syntax.conj wp (Syntax.conj wq (Syntax.eqF (add d (num 3)) (add (S d) (num 3)))))))

theorem ltMatrix (ha : Value d a) (hb : Value d b) :
    Matrix d (A.Model.node 7 a b) := by
  obtain ⟨p,wp,hp⟩ := ha (S (S d)) (add d (num 3))
  obtain ⟨q,wq,hq⟩ := hb (S (S d)) (add (S d) (num 3))
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 7 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.ex (add d (num 3)) (Syntax.ex (add (S d) (num 3))
    (Syntax.conj wp (Syntax.conj wq (Syntax.memF (add d (num 3)) (add (S d) (num 3)))))))

theorem impMatrix (ha : Matrix d a) (hb : Matrix d b) :
    Matrix d (A.Model.node 8 a b) := by
  obtain ⟨p,wp,hp⟩ := ha
  obtain ⟨q,wq,hq⟩ := hb
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 8 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.imp wp wq)

theorem conjMatrix (ha : Matrix d a) (hb : Matrix d b) :
    Matrix d (A.Model.node 9 a b) := by
  obtain ⟨p,wp,hp⟩ := ha
  obtain ⟨q,wq,hq⟩ := hb
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 9 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.conj wp wq)

theorem allMatrix (ha : Value d a) (hb : Matrix (S d) b) :
    Matrix d (A.Model.node 11 a b) := by
  obtain ⟨p,wp,hp⟩ := ha (S (S d)) (add (S d) (num 3))
  obtain ⟨q,wq,hq⟩ := hb
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 11 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.ex (add (S d) (num 3)) (Syntax.conj wp
    (Syntax.all (add d (num 3)) (Syntax.imp (Syntax.conj
      (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add d (num 3))) (Syntax.code (B.ArithGraph.natural (m := 1) 0).body)))
      (Syntax.memF (add d (num 3)) (add (S d) (num 3)))) wq))))

theorem exMatrix (ha : Value d a) (hb : Matrix (S d) b) :
    Matrix d (A.Model.node 12 a b) := by
  obtain ⟨p,wp,hp⟩ := ha (S (S d)) (add (S d) (num 3))
  obtain ⟨q,wq,hq⟩ := hb
  let σ := assignment a b d p q (num 0) (num 0)
  have h := run 12 (by decide) σ hp hq
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.ex (add (S d) (num 3)) (Syntax.conj wp
    (Syntax.ex (add d (num 3)) (Syntax.conj (Syntax.conj
      (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add d (num 3))) (Syntax.code (B.ArithGraph.natural (m := 1) 0).body)))
      (Syntax.memF (add d (num 3)) (add (S d) (num 3)))) wq))))

theorem botMatrix (d : M) : Matrix d (A.Model.node 10 (num 0) (num 0)) := by
  let σ := assignment (num 0) (num 0) d (num 0) (num 0) (num 0) (num 0)
  have h := run 10 (by decide) σ base base
  have out := matrixOut σ _ _ _ h
  exact out (Syntax.neg (Syntax.all (num 0) (Syntax.eqF (num 0) (num 0))))

theorem nilBlock (ha : Matrix d a) : Block d (pair (num 0) a) := by
  obtain ⟨p,wp,hp⟩ := ha
  let σ := assignment a (num 0) d p (num 0) (num 0) (num 0)
  have h := run 13 (by decide) σ hp base
  obtain ⟨q,wq,hq⟩ := blockOut σ _ _ _ _ h wp
  exact ⟨num 0,a,q,rfl,wq,hq⟩

theorem succBlock {k : M} (ha : Block (S d) (pair k a)) : Block d (pair (S k) a) := by
  obtain ⟨j,b,p,e,wp,hp⟩ := ha
  obtain ⟨hj,hb⟩ := pair_inj e
  subst j b
  let σ := assignment a (num 0) d p (num 0) k (num 0)
  have h := run 14 (by decide) σ hp base
  obtain ⟨q,wq,hq⟩ := blockOut σ _ _ _ _ h
    (Syntax.ex (add d (num 3)) (Syntax.conj (Syntax.ex (num 0) (Syntax.conj (Syntax.eqF (num 0) (add d (num 3))) (Syntax.code (B.ArithGraph.natural (m := 1) 0).body))) wp))
  exact ⟨S k,a,q,rfl,wq,hq⟩

theorem answer (ha : Block (num 0) b) :
    ∃ v, Formed v ∧ sat (ext b (ext v Fin.elim0)) ordinary := by
  obtain ⟨k,a,p,rfl,wp,hp⟩ := ha
  let σ := assignment a (num 0) (num 0) p (num 0) k (num 0)
  have h := run 15 (by decide) σ hp base
  refine ⟨p,wp,?_⟩
  unfold ordinary I.Program.atom
  apply (sat_prov _ _).mpr
  exact h

theorem implication_row {p q : M}
    (hp : Derives (H.pack 4 [a,d,p])) (hq : Derives (H.pack 4 [b,d,q])) :
    Derives (H.pack 4 [A.Model.node 8 a b,d,Source.impS p q]) :=
  run 8 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

theorem conjunction_row {p q : M}
    (hp : Derives (H.pack 4 [a,d,p])) (hq : Derives (H.pack 4 [b,d,q])) :
    Derives (H.pack 4 [A.Model.node 9 a b,d,Source.andS p q]) :=
  run 9 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

theorem false_row (d : M) :
    Derives (H.pack 4 [A.Model.node 10 (num 0) (num 0),d,
      Source.negS (Source.allS (num 0) (Source.equal (num 0) (num 0)))]) :=
  run 10 (by decide) (assignment (num 0) (num 0) d (num 0) (num 0) (num 0) (num 0)) base base

def guardAt (d : M) :=
  Source.exS (num 0) (Source.andS (Source.equal (num 0) (add d (num 3)))
    (num (B.ArithGraph.natural (m := 1) 0).body.code))

theorem guardAt_formed (d : M) : Formed (guardAt d) :=
  Syntax.ex _ (Syntax.conj (Syntax.eqF _ _) (Syntax.code (B.ArithGraph.natural (m := 1) 0).body))

theorem extend_row {a d k v : M} (p : Derives (H.pack 5 [k,a,S d,v])) :
    Derives (H.pack 5 [S k,a,d,Source.exS (add d (num 3)) (Source.andS (guardAt d) v)]) :=
  run 14 (by decide) (assignment a (num 0) d v (num 0) k (num 0)) p base

theorem finish_row {a k v : M} (p : Derives (H.pack 5 [k,a,num 0,v])) :
    sat (ext (pair k a) (ext v Fin.elim0)) ordinary := by
  unfold ordinary I.Program.atom
  apply (sat_prov _ _).mpr
  exact run 15 (by decide) (assignment a (num 0) (num 0) v (num 0) k (num 0)) p base

theorem empty_row {a v : M} (p : Derives (H.pack 4 [a,num 0,v])) :
    sat (ext (pair (num 0) a) (ext v Fin.elim0)) ordinary :=
  finish_row (a := a) (k := num 0) (v := v) (run 13 (by decide)
    (assignment a (num 0) (num 0) v (num 0) (num 0) (num 0)) p base)

/-- Keep the outputs of the Horn clauses. In particular the caller can
use one chosen value row twice without proving output uniqueness. -/
def localZero (z : M) :=
  Source.exS (num 0) (Source.andS (Source.equal (num 0) z) (num (B.nm 0 0).code))

def atomAt (d p q : M) (rel : M → M → M) :=
  let x := add d (num 3)
  let y := add (S d) (num 3)
  Source.exS x (Source.exS y (Source.andS p (Source.andS q (rel x y))))

theorem zero_row (d j z : M) :
    Derives (H.pack 3 [A.Model.node 1 (num 0) (num 0),d,j,z,localZero z]) :=
  run 1 (by decide) (assignment (num 0) (num 0) j z (num 0) (num 0) d) base base

theorem equal_row {p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S d),add d (num 3),p]))
    (hq : Derives (H.pack 3 [b,d,S (S d),add (S d) (num 3),q])) :
    Derives (H.pack 4 [A.Model.node 6 a b,d,atomAt d p q Source.equal]) :=
  run 6 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

theorem member_row {p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S d),add d (num 3),p]))
    (hq : Derives (H.pack 3 [b,d,S (S d),add (S d) (num 3),q])) :
    Derives (H.pack 4 [A.Model.node 7 a b,d,atomAt d p q Source.member]) :=
  run 7 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

theorem start_row {a d v : M} (p : Derives (H.pack 4 [a,d,v])) :
    Derives (H.pack 5 [num 0,a,d,v]) :=
  run 13 (by decide) (assignment a (num 0) d v (num 0) (num 0) (num 0)) p base


def high (j : M) := add j (num 3)
def loc (i : Nat) (x p : M) := Source.exS (num i) (Source.andS (Source.equal (num i) x) p)
def nextAt (j z p : M) :=
  Source.exS (high j) (Source.andS p
    (loc 0 (high j) (loc 1 z (num (B.succAt 0 1).code))))
def opAt (op : B.ArithGraph.Ternary) (j z p q : M) :=
  Source.exS (high j) (Source.exS (high (S j)) (Source.andS p (Source.andS q
    (loc 0 (high j) (loc 1 (high (S j)) (loc 2 z (num (op (j := 3) 0 1 2).body.code)))))))
def testAt (d : M) := Source.andS (guardAt d) (Source.member (high d) (high (S d)))
def univAt (d p q : M) :=
  Source.exS (high (S d)) (Source.andS p (Source.allS (high d) (Source.impS (testAt d) q)))
def existAt (d p q : M) :=
  Source.exS (high (S d)) (Source.andS p (Source.exS (high d) (Source.andS (testAt d) q)))

private theorem rowValueEval (σ : Fin 10 → M) (a d j z p : T) :
    val σ (I.Translate.value a d j z p) =
      H.pack 3 [val σ a,val σ d,val σ j,val σ z,val σ p] := rfl

private theorem rowExEval (σ : Fin 10 → M) (i p : T) :
    val σ (I.Program.exF i p) = Source.exS (val σ i) (val σ p) := rfl

private theorem rowAndEval (σ : Fin 10 → M) (p q : T) :
    val σ (I.Program.andF p q) = Source.andS (val σ p) (val σ q) := rfl

private theorem rowLocEval (σ : Fin 10 → M) (i : Nat) (x p : T) :
    val σ (localize i x p) = loc i (val σ x) (val σ p) := rfl

/-- Normalize the clause while its arithmetic template is abstract,
so the fixed template code remains an atomic numeral. -/
private theorem binary_row (tag : Nat) (op : B.ArithGraph.Ternary)
    (hc : I.Translate.binary tag op ∈ program) {j z p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S j),high j,p]))
    (hq : Derives (H.pack 3 [b,d,S (S j),high (S j),q])) :
    Derives (H.pack 3 [A.Model.node tag a b,d,j,z,opAt op j z p q]) := by
  have h := fire (I.Translate.binary tag op) hc (assignment a b d j z p q) hp hq
  dsimp only [I.Translate.binary,I.Program.two] at h
  simp only [rowValueEval,rowExEval,rowAndEval,rowLocEval] at h
  exact h

theorem var_row (i l j z : M) (e : S (add i l) = d) :
    Derives (H.pack 3 [A.Model.node 0 i (num 0),d,j,z,Source.equal (high l) z]) := by
  have eq : add l (S i) = d := by rw [add_succ, add_comm l i, e]
  rw [← eq]
  exact run 0 (by decide) (assignment i l j z (num 0) (num 0) (num 0)) base base

theorem succ_row {j z p : M}
    (hp : Derives (H.pack 3 [a,d,S j,high j,p])) :
    Derives (H.pack 3 [A.Model.node 2 a (num 0),d,j,z,nextAt j z p]) :=
  run 2 (by decide) (assignment (num 0) (num 0) j z a p d) hp base

theorem add_row {j z p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S j),high j,p]))
    (hq : Derives (H.pack 3 [b,d,S (S j),high (S j),q])) :
    Derives (H.pack 3 [A.Model.node 3 a b,d,j,z,opAt B.ArithGraph.addition j z p q]) :=
  binary_row 3 B.ArithGraph.addition
    (List.getElem_mem (by decide : 3 < program.length)) hp hq

theorem mul_row {j z p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S j),high j,p]))
    (hq : Derives (H.pack 3 [b,d,S (S j),high (S j),q])) :
    Derives (H.pack 3 [A.Model.node 4 a b,d,j,z,opAt B.ArithGraph.multiplication j z p q]) :=
  binary_row 4 B.ArithGraph.multiplication
    (List.getElem_mem (by decide : 4 < program.length)) hp hq

theorem pow_row {j z p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S j),high j,p]))
    (hq : Derives (H.pack 3 [b,d,S (S j),high (S j),q])) :
    Derives (H.pack 3 [A.Model.node 5 a b,d,j,z,opAt B.ArithGraph.exponentiation j z p q]) :=
  binary_row 5 B.ArithGraph.exponentiation
    (List.getElem_mem (by decide : 5 < program.length)) hp hq

theorem univ_row {p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S d),high (S d),p]))
    (hq : Derives (H.pack 4 [b,S d,q])) :
    Derives (H.pack 4 [A.Model.node 11 a b,d,univAt d p q]) :=
  run 11 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

theorem exist_row {p q : M}
    (hp : Derives (H.pack 3 [a,d,S (S d),high (S d),p]))
    (hq : Derives (H.pack 4 [b,S d,q])) :
    Derives (H.pack 4 [A.Model.node 12 a b,d,existAt d p q]) :=
  run 12 (by decide) (assignment a b d p q (num 0) (num 0)) hp hq

#print axioms add_row
#print axioms mul_row
#print axioms pow_row

end LTF.B.FromTape.Translate
