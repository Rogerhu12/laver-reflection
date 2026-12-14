import LTF.TOP3.NameAccumulate

/-! The actual finite recursion formula decides its prescribed
numerical output at every internal assignment. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)
variable {B₀ : Binary} {N : Ternary}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

variable (rule : Recipe L p v hd B₀ N x F)
include rule

theorem bodyAnswer (p₁ : lt (num 1) h) (i j q : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z)
    (hc : lt (existsC (num m) (checks B₀ N (B.ArithGraph.u i) (B.ArithGraph.u j)
      (B.ArithGraph.u q) (B.ArithGraph.fresh m))) d) :
    Out (signs L p v hd)
      (existsC (num m) (checks B₀ N (B.ArithGraph.u i) (B.ArithGraph.u j)
        (B.ArithGraph.u q) (B.ArithGraph.fresh m))) w (z = beta (F k)) := by
  constructor
  · rintro rfl y e
    apply f.witnessAt hc e
    intro y h
    obtain ⟨c,ok,tab⟩ := rule.construct xs ys h (delayFour ..)
    obtain ⟨u,hit,gs⟩ := install y (exLow hc).1 ok
    exact ⟨u,hit,validate g hd f rule p₁ (B.ArithGraph.u i) (B.ArithGraph.u j)
      (B.ArithGraph.u q) (B.ArithGraph.fresh m) ((xs.stable h).alt hit (apart i))
      ((ys.stable h).alt hit (apart j)) ((zs.stable h).alt hit (apart q)) gs tab (exLow hc).2⟩
  intro bad
  let D := (naturalTest L p d (num i.val) x).both
    ((naturalTest L p d (num j.val) k).both (target L p d (num q.val) (F k) False))
  apply f.someNo (D := D) hc ⟨xs,ys,z,zs,iff_of_false bad id⟩
  intro y u own hit
  have a : Load y (num i.val) (beta x) := own.1
  have b : Load y (num j.val) (beta k) := own.2.1
  obtain ⟨z,r,no⟩ := own.2.2
  obtain ⟨c,gs⟩ := get u (exLow hc).1
  exact fun {_} step => invalidate g hd f rule (B.ArithGraph.u i) (B.ArithGraph.u j) (B.ArithGraph.u q)
    (B.ArithGraph.fresh m) (a.alt hit (apart i)) (b.alt hit (apart j)) (r.alt hit (apart q))
    gs no.mp (exLow hc).2 step

theorem recursionAnswer (p₁ : lt (num 1) h) (i j q : Fin m)
    (xs : Load w (num i.val) (beta x)) (ys : Load w (num j.val) (beta k))
    (zs : Load w (num q.val) z) (hc : lt (label (B.ArithGraph.recursion B₀ N i j q)) d) :
    Out (signs L p v hd) (label (B.ArithGraph.recursion B₀ N i j q)) w
      (z = beta (F k)) := by
  rw [recursionLabel] at hc ⊢
  have l := (conjLow hc).2
  have body := bodyAnswer g hd f rule p₁ i j q xs ys zs (conjLow l).2
  constructor
  · intro good
    apply f.joinYes hc
    · exact fun {_} e => (naturalFor g hd f p₁ i (conjLow hc).1 xs e).1 ⟨x,rfl⟩
    apply f.joinYes l
    · exact fun {_} e => (naturalFor g hd f p₁ j (conjLow l).1 ys e).1 ⟨k,rfl⟩
    exact fun {_} step => body.1 good step
  intro bad
  exact f.joinNo hc (.inr (f.joinNo l (.inr (fun {_} step => body.2 bad step))))

#print axioms recursionAnswer
end LTF.TOP3.Command.Names.Recursion
