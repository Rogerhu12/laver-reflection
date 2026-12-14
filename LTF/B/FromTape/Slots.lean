import LTF.B.FromTape.Localize
import LTF.B.FromTape.Graph
import LTF.B.FromTape.TranslateFire

/-! Eliminate the implementation's local input slots once the result
and two operands have been opened. The order is result, left, right.
Each shift only needs a bound on the preceding graph, even though the
left name can be below the right name. -/
namespace LTF.B.FromTape
open LTF.A.Model
open Source (equal member negS impS andS exS allS Change)
open LTF.B.FromTape.Syntax (Formed)
open Fresh (Shift openAt)
open Translate (loc high)
open Pad (Both same)
variable {M : Type} [Ops M] [IsPA M] {x y z a b c d : M}

namespace Slots

def Outside (x : M) := num 0 ≠ x ∧ num 1 ≠ x ∧ num 2 ≠ x

theorem outside (j : M) : Outside (high j) := by
  have h₂ : lt (num 2 : M) (num 3) := by rw [numeral 2]; exact lt_succ_self _
  have h₁₂ : lt (num 1 : M) (num 2) := by rw [numeral 1]; exact lt_succ_self _
  have h : lt (num 2) (high j) := lt_of_lt_of_le h₂ (le_add_left _ _)
  have h₁ : lt (num 1) (high j) := lt_trans h₁₂ h
  have h₀ : lt (num 0) (high j) := lt_trans zero_lt_one h₁
  exact ⟨fun e => lt_irrefl (high j) (e ▸ h₀),fun e => lt_irrefl (high j) (e ▸ h₁),
    fun e => lt_irrefl (high j) (e ▸ h)⟩

theorem chain (p : Both a b) (q : Both b c) : Both a c :=
  ⟨p.1.trans q.1,q.2.trans p.2⟩

theorem underLoc (k : Nat) (t : M) (p : Both a b) :
    Both (loc k t a) (loc k t b) :=
  Pad.Both.ex _ ((same (Syntax.eqF _ _)).conj p)

/-- Move the substitution for slot 0 through the still localized slot 1. -/
theorem two (hx : Outside x) (hy : Outside y) (wa : Formed a) (wb : Formed b)
    (wc : Formed c) (p : ChangeNames (num 0) x a b) (q : ChangeNames (num 1) y b c) :
    Both c (loc 0 x (loc 1 y a)) := by
  have ne : (num 1 : M) ≠ num 0 := fun h => (by decide : (1 : Nat) ≠ 0) (num_inj.mp h)
  have e : ChangeNames (num 0) x (equal (num 1) y) (equal (num 1) y) :=
    ChangeNames.eqF (.inr ⟨ne,rfl⟩) (.inr ⟨hy.1.symm,rfl⟩)
  have r : ChangeNames (num 0) x (loc 1 y a) (loc 1 y b) :=
    (e.conj p).ex ne hx.2.1
  have v := Syntax.eqF (num 1) y
  exact chain (q.localize hy.2.1 wb wc)
    (r.localize hx.1 (Syntax.ex _ (Syntax.conj v wa)) (Syntax.ex _ (Syntax.conj v wb)))

theorem three (hx : Outside x) (hy : Outside y) (hz : Outside z)
    (p : Shift (num 2) z a b) (q : Shift (num 0) x b c) (r : Shift (num 1) y c d) :
    Both d (loc 0 x (loc 1 y (loc 2 z a))) := by
  have s := two hx hy p.view.2.2.1 q.view.2.2.1 r.view.2.2.1 q.changeNames r.changeNames
  exact chain s (underLoc 0 x (underLoc 1 y (p.localize hz.2.2)))

def code (op : B.ArithGraph.Ternary) : M := num (op (j := 3) 0 1 2).body.code

/-- Choose the three temporaries above any prescribed internal bound.
The output slot is opened first, as in a nested value computation. -/
theorem operation (op : B.ArithGraph.Ternary) (k : M) :
    ∃ z x y a b c, lt k z ∧ lt z x ∧ lt x y ∧
      Shift (num 2) z (code op) a ∧ Shift (num 0) x a b ∧
      Shift (num 1) y b c ∧ Both c (loc 0 x (loc 1 y (loc 2 z (code op)))) := by
  have w : Formed (code op : M) := Syntax.code (op (j := 3) 0 1 2).body
  have above (s t : M) : lt s (high (pair s t)) ∧ lt t (high (pair s t)) :=
    ⟨lt_of_lt_of_le (fst_lt_pair s t) (le_add_right _ _),
     lt_of_lt_of_le (snd_lt_pair s t) (le_add_right _ _)⟩
  let z := high (pair k (code op))
  obtain ⟨a,p⟩ := openAt (num 2) w (above k (code op)).2
  let x := high (pair z a)
  obtain ⟨b,q⟩ := openAt (num 0) p.view.2.2.1 (above z a).2
  let y := high (pair x b)
  obtain ⟨c,r⟩ := openAt (num 1) q.view.2.2.1 (above x b).2
  exact ⟨z,x,y,a,b,c,(above k (code op)).1,(above z a).1,(above x b).1,
    p,q,r,three (outside _) (outside _) (outside _) p q r⟩

/-- A direct specialization when the operand names themselves can be
substituted without capture. The common-name variant above handles an
opened value whose original binder occurred inside the template. -/
theorem opAt (op : B.ArithGraph.Ternary) (j m : M)
    (wp : Formed a) (wq : Formed b) {u v w : M}
    (wu : Formed u) (wv : Formed v) (ww : Formed w)
    (out : ChangeNames (num 2) (high m) (code op) u)
    (left : ChangeNames (num 0) (high j) u v)
    (right : ChangeNames (num 1) (high (S j)) v w) :
    Both (exS (high j) (exS (high (S j)) (andS a (andS b w))))
      (Translate.opAt op j (high m) a b) := by
  have h := two (outside j) (outside (S j)) wu wv ww left right
  have c : Formed (code op : M) := Syntax.code (op (j := 3) 0 1 2).body
  have k := underLoc 0 (high j) (underLoc 1 (high (S j))
    (out.localize (outside m).2.2 c wu))
  exact Pad.Both.ex _ (Pad.Both.ex _ ((same wp).conj ((same wq).conj (chain h k))))

#check three
#print axioms three
end Slots
end LTF.B.FromTape
