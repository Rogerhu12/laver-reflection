import LTF.EXPORT.TranslationRelated

namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.B.FromTape
open LTF.B.FromTape.Translate
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M] {C a b c d : M} {r : Nat}

private theorem different {x r : Nat} (h : x < r) : (num x : M) ≠ num r :=
  fun e => (Nat.ne_of_lt h) (num_inj.mp e)

theorem equalKernel (nc : Named (num r) C) (x y : Nat) (hx : x < r) (hy : y < r) :
    Related C r (Source.equal (num x) (num y)) (Source.equal (num x) (num y)) :=
  Related.refl nc.1 (Formed.equal _ _) (Self.equal _ _)
    (Absent.equal (different hx) (different hy))

theorem memberKernel (nc : Named (num r) C) (x y : Nat) (hx : x < r) (hy : y < r) :
    Related C r (Source.member (num x) (num y)) (Source.member (num x) (num y)) :=
  Related.refl nc.1 (Formed.member _ _) (Self.member _ _)
    (Absent.member (different hx) (different hy))

private theorem sourceConjunction (p q : M) :
    Source.andS p q = andCode p q := rfl

private theorem sourceExistential (x p : M) :
    Source.exS x p = notCode (universal x (notCode p)) := rfl

namespace Related

theorem atom (rel : M → M → M) (nc : Named (num r) C) (n : Nat)
    (hn : n < r) (hs : n+1 < r)
    (kernel : Related C r (rel (num n) (S (num n))) (rel (num n) (S (num n))))
    (p : Related C r a b) (q : Related C r c d) :
    Related C r (Translate.atom (num n) a c rel) (Translate.atom (num n) b d rel) := by
  have ds : S (num n : M) ≠ num r := by
    simpa only [numeral] using (different (M := M) hs)
  exact ((p.conj (q.conj kernel)).«exists» (S (num n)) nc ds).«exists»
    (num n) nc (different hn)

theorem restrict (nc : Named (num r) C) (n : Nat) (hn : n < r) (hs : n+1 < r) :
    Related C r (Graph.restrict (num n)) (Graph.restrict (num n)) := by
  have h := (natKernel nc n (n+2) hn).conj (memberKernel nc n (n+1) hn hs)
  simpa only [Graph.restrict,numeral,sourceConjunction] using h

theorem univ (nc : Named (num r) C) (n : Nat) (hn : n < r) (hs : n+1 < r)
    (p : Related C r a b) (q : Related C r c d) :
    Related C r (Graph.univ (num n) a c) (Graph.univ (num n) b d) := by
  have ds : S (num n : M) ≠ num r := by
    simpa only [numeral] using (different (M := M) hs)
  have inner := ((restrict nc n hn hs).imp q).all (num n) nc (different hn)
  exact (p.conj inner).«exists» (S (num n)) nc ds

theorem exist (nc : Named (num r) C) (n : Nat) (hn : n < r) (hs : n+1 < r)
    (p : Related C r a b) (q : Related C r c d) :
    Related C r (Graph.exist (num n) a c) (Graph.exist (num n) b d) := by
  have ds : S (num n : M) ≠ num r := by
    simpa only [numeral] using (different (M := M) hs)
  have inner := ((restrict nc n hn hs).conj q).«exists» (num n) nc (different hn)
  exact (p.conj inner).«exists» (S (num n)) nc ds

theorem binder (nc : Named (num r) C) (n : Nat) (hn : n < r)
    (p : Related C r a b) :
    Related C r (Graph.binder (num n) a) (Graph.binder (num n) b) := by
  have h := (natKernel nc n (n+1) hn).conj p
  have out := h.«exists» (num n) nc (different hn)
  simpa only [Graph.binder,numeral,sourceConjunction,sourceExistential] using out

end Related
end LTF.EXPORT.Translation
