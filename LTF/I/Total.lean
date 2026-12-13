import LTF.I.Endpoint

namespace LTF.I
namespace Translate
open Laver.Arith (Env)
open B.Internal
open Program (T)

/- The clause indices below use the order in Translate.program.
Each application keeps the output as an unevaluated term until its
last field is hidden, avoiding any expansion of large numeral codes. -/
private abbrev D := Horn.Derivation program

private def slots (a b c d e f g : Nat) : Env 10 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

private theorem run (i : Nat) (hi : i < program.length)
    (σ : Env program[i].arity)
    (l : D (program[i].lhs.eval σ)) (r : D (program[i].rhs.eval σ)) :
    D (program[i].head.eval σ) :=
  .applyRule (List.getElem_mem hi) σ l r

private theorem termOut (σ : Env 10) (a d j z p : T)
    (h : D ((value a d j z p).eval σ)) :
    ∃ q, D (B.node 3 [a.eval σ,d.eval σ,j.eval σ,z.eval σ,q]) :=
  ⟨p.eval σ,h⟩

private theorem matrixOut (σ : Env 10) (a d p : T)
    (h : D ((matrix a d p).eval σ)) :
    ∃ q, D (B.node 4 [a.eval σ,d.eval σ,q]) :=
  ⟨p.eval σ,h⟩

private theorem blockOut (σ : Env 10) (k a d p : T)
    (h : D ((block k a d p).eval σ)) :
    ∃ q, D (B.node 5 [k.eval σ,a.eval σ,d.eval σ,q]) :=
  ⟨p.eval σ,h⟩

/-- Every term has a value graph at the requested output name.
The temporary names are taken from the supplied starting index. -/
theorem valueTotal {d : Nat} (t : A.Tm d) (j z : Nat) :
    ∃ p, Horn.Derivation program (B.node 3 [t.code,d,j,z,p]) := by
  induction t generalizing j z with
  | var i =>
    let l := d - (i.val+1)
    let σ := slots i.val l j z 0 0 0
    have h := run 0 (by decide) σ .zero .zero
    have r := termOut σ _ _ _ _ _ h
    change ∃ p, D (B.node 3 [(A.Tm.var i).code,l+(i.val+1),j,z,p]) at r
    rw [show l+(i.val+1) = d from Nat.sub_add_cancel i.isLt] at r
    exact r
  | zero =>
    let σ := slots 0 0 j z 0 0 d
    have h := run 1 (by decide) σ .zero .zero
    have r := termOut σ _ _ _ _ _ h
    exact r
  | succ a ih =>
    obtain ⟨p,hp⟩ := ih (j+1) (j+3)
    let σ := slots 0 0 j z a.code p d
    have h := run 2 (by decide) σ hp .zero
    have r := termOut σ _ _ _ _ _ h
    exact r
  | add a b ih jh =>
    obtain ⟨p,hp⟩ := ih (j+2) (j+3)
    obtain ⟨q,hq⟩ := jh (j+2) (j+1+3)
    let σ := slots a.code b.code d j z p q
    have h := run 3 (by decide) σ hp hq
    have r := termOut σ _ _ _ _ _ h
    exact r
  | mul a b ih jh =>
    obtain ⟨p,hp⟩ := ih (j+2) (j+3)
    obtain ⟨q,hq⟩ := jh (j+2) (j+1+3)
    let σ := slots a.code b.code d j z p q
    have h := run 4 (by decide) σ hp hq
    have r := termOut σ _ _ _ _ _ h
    exact r
  | pow a b ih jh =>
    obtain ⟨p,hp⟩ := ih (j+2) (j+3)
    obtain ⟨q,hq⟩ := jh (j+2) (j+1+3)
    let σ := slots a.code b.code d j z p q
    have h := run 5 (by decide) σ hp hq
    have r := termOut σ _ _ _ _ _ h
    exact r

theorem matrixTotal {d : Nat} (t : A.Bd d) :
    ∃ p, Horn.Derivation program (B.node 4 [t.code,d,p]) := by
  induction t with
  | @eq n a b =>
    obtain ⟨p,hp⟩ := valueTotal a (n+2) (n+3)
    obtain ⟨q,hq⟩ := valueTotal b (n+2) (n+1+3)
    let σ := slots a.code b.code n p q 0 0
    have h := run 6 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r
  | @lt n a b =>
    obtain ⟨p,hp⟩ := valueTotal a (n+2) (n+3)
    obtain ⟨q,hq⟩ := valueTotal b (n+2) (n+1+3)
    let σ := slots a.code b.code n p q 0 0
    have h := run 7 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r
  | @imp n a b ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    let σ := slots a.code b.code n p q 0 0
    have h := run 8 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r
  | @conj n a b ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    let σ := slots a.code b.code n p q 0 0
    have h := run 9 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r
  | @bot n =>
    let σ := slots 0 0 n 0 0 0 0
    have h := run 10 (by decide) σ .zero .zero
    have r := matrixOut σ _ _ _ h
    exact r
  | @all n a b ih =>
    obtain ⟨p,hp⟩ := valueTotal a (n+2) (n+1+3)
    obtain ⟨q,hq⟩ := ih
    let σ := slots a.code b.code n p q 0 0
    have h := run 11 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r
  | @ex n a b ih =>
    obtain ⟨p,hp⟩ := valueTotal a (n+2) (n+1+3)
    obtain ⟨q,hq⟩ := ih
    let σ := slots a.code b.code n p q 0 0
    have h := run 12 (by decide) σ hp hq
    have r := matrixOut σ _ _ _ h
    exact r

private theorem prefixTotal (k a d : Nat)
    (h : ∃ p, D (B.node 4 [a,d+k,p])) :
    ∃ p, D (B.node 5 [k,a,d,p]) := by
  induction k generalizing d with
  | zero =>
    obtain ⟨p,hp⟩ := h
    let σ := slots a 0 d p 0 0 0
    have u := run 13 (by decide) σ hp .zero
    have r := blockOut σ _ _ _ _ u
    exact r
  | succ k ih =>
    rw [show d + (k+1) = d+1+k by omega] at h
    obtain ⟨p,hp⟩ := ih (d+1) h
    let σ := slots a 0 d p 0 k 0
    have u := run 14 (by decide) σ hp .zero
    have r := blockOut σ _ _ _ _ u
    exact r

theorem ordinaryTotal (p : A.Block 0) :
    ∃ q, Horn.Derivation program (B.node 6 [p.code,q]) := by
  obtain ⟨q,hq⟩ := prefixTotal p.arity p.body.code 0 (matrixTotal p.body)
  let σ := slots p.body.code 0 0 q 0 p.arity 0
  exact ⟨q,run 15 (by decide) σ hq .zero⟩

end Translate

/-- Totality in the standard numbers, with the special output for a
fixed period instance. No uniqueness or semantic assertion is used. -/
theorem translateTotal (p : A.Block 0) : ∃ q, translated p.code q := by
  by_cases h : ∃ k, FixedInstance k p.code
  · obtain ⟨k,hk⟩ := h
    exact ⟨B.sigmaCode k,.inl ⟨k,hk,rfl⟩⟩
  · obtain ⟨q,hq⟩ := Translate.ordinaryTotal p
    exact ⟨q,.inr ⟨h,hq⟩⟩

theorem translateInstanceTotal {b a : Nat} (h : A.formSigma1 b (A.Code.length a) = true) :
    ∃ q, translated (A.substCode b a) q := by
  obtain ⟨p,hp⟩ := (A.formSigma1_iff _ _).mp (A.substCode_form h)
  rw [← hp]
  exact translateTotal p

end LTF.I
