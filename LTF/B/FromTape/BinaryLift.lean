import LTF.B.FromTape.BinaryOpen

/-! Assembly of the term induction step for addition, multiplication
or exponentiation from its graph calculation. -/
namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
open Translate (high opAt)
open Translate.Graph (binaryValue)
open Change (Result diff)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] [IsPA M]
variable {src : M → M → M → M → M} {dst : B.ArithGraph.Ternary}

theorem binary (law : Law src dst) : NatBinary src dst := by
  intro d z j y f g p q room left right
  have scope : TermScope d (S z) j f p :=
    ⟨left.1.1,left.1.2.1,left.1.2.2.1,left.1.2.2.2.1⟩
  have sf : Formed (binaryValue src z f g) :=
    formedRow (S z) (S (S z)) left.1.1 right.1.1
      (law.formed (S z) (S (S z)) z (S (S (S z))))
  have sp : Formed (opAt dst j (high y) p q) :=
    formedRow (high j) (high (S j)) left.1.2.1 right.1.2.1
      (formedPlaced dst (high j) (high (S j)) (high y))
  have result : ∀ C s u, Run d (binaryValue src z f g) (opAt dst j (high y) p q) C s u →
      ∀ t r w, Shift z t s r → Shift (high y) t u w → Output C t r w := by
    intro C s u run
    obtain ⟨a,b,m,n,rfl,rfl,hf,hg,sa,sm⟩ := project law room scope run
    intro t r w hs hu
    exact opened law room left right hf hg sa sm hs hu
  refine ⟨⟨sf,sp,?_,?_,?_⟩,fun C s u run t r w _ _ _ hs hu =>
    (result C s u run t r w hs hu).2⟩
  · intro i t hi ne
    exact sourceQuiet law ne (fun e k => left.1.2.2.1 i k hi e)
      (fun e k => right.1.2.2.1 i k hi e) t
  · intro i t hi ne
    exact targetQuiet dst ne (fun e k => left.1.2.2.2.1 i k hi e)
      (fun e k => right.1.2.2.2.1 i k hi e) t
  · intro C s u run
    refine ⟨?_,?_,fun t r w hs hu => (result C s u run t r w hs hu).1⟩
    · obtain ⟨a,b,m,n,rfl,rfl,hf,hg,_,_⟩ := project law room scope run
      have hf' := (left.1.2.2.2.2 C a m hf).1
      have hg' := (right.1.2.2.2.2 C b n hg).1
      intro i t hi low
      have lo := lt_trans low (lt_succ_self _)
      exact sourceQuiet law (diff low) (fun _ k => hf' i k hi lo)
        (fun _ k => hg' i k hi (lt_trans lo (lt_succ_self _))) t
    · obtain ⟨a,b,m,n,rfl,rfl,hf,hg,_,_⟩ := project law room scope run
      have hp := (left.1.2.2.2.2 C a m hf).2.1
      have hq := (right.1.2.2.2.2 C b n hg).2.1
      intro i t hi low
      have lo := lt_trans low room.2.2
      exact targetQuiet dst (diff low) (fun _ k => hp i k hi lo)
        (fun _ k => hq i k hi (lt_trans lo (lt_succ_self _))) t

#check binary
#print axioms binary
end LTF.B.FromTape.Witness.Walk.Binary
