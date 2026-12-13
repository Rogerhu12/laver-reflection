import LTF.UG3.Language

namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Ordered (op)
open Three (off tag)
set_option maxRecDepth 8192

def Valid (x : Nat) := x = 10 ∨ x = 11 ∨ (31 ≤ x ∧ x ≤ 34) ∨ (41 ≤ x ∧ x ≤ 44) ∨ 80 ≤ x
theorem high {x : Nat} (h : 80 ≤ x) : Valid x := Or.inr (Or.inr (Or.inr (Or.inr h)))
theorem Valid.away {x : Nat} (h : Valid x) (a : Nat) (l : 45 ≤ a) (u : a < 80) :
    a ≠ x := by unfold Valid at h; omega

abbrev Template := Nat → Nat → Nat → Nat → Nat → Formula
def calls (f : Template) := all 60 (all 61 (all 62 (all 63 (all 64 (f 60 61 62 63 64)))))
def Uniform (f : Template) := ∀ a b c d e x y : Nat, 60 ≤ x → x ≤ 64 → Valid y →
  (f a b c d e).allowed x y = true ∧
  (f a b c d e).change x y = f (substAt x y a) (substAt x y b) (substAt x y c)
    (substAt x y d) (substAt x y e)

def invoke {Γ : List Formula} {f : Template} {a b c d e : Nat}
    (w : Seq Γ (calls f)) (z : Uniform f) (ha : Valid a) (hb : Valid b)
    (hc : Valid c) (hd : Valid d) (he : Valid e) : Seq Γ (f a b c d e) := by
  have p0 := z 60 61 62 63 64 60 a (by decide) (by decide) ha
  have w0 : Seq Γ (all 61 (all 62 (all 63 (all 64 (f a 61 62 63 64))))) := by
    have t := w.inst a (by simp [allowed,(ha.away 61 (by decide) (by decide)),(ha.away 62 (by decide) (by decide)),(ha.away 63 (by decide) (by decide)),(ha.away 64 (by decide) (by decide)),p0.1])
    simpa [change,p0.2,substAt] using t
  have p1 := z a 61 62 63 64 61 b (by decide) (by decide) hb
  have w1 : Seq Γ (all 62 (all 63 (all 64 (f a b 62 63 64)))) := by
    have t := w0.inst b (by simp [allowed,(hb.away 62 (by decide) (by decide)),(hb.away 63 (by decide) (by decide)),(hb.away 64 (by decide) (by decide)),p1.1])
    simpa [change,p1.2,substAt,(ha.away 61 (by decide) (by decide)).symm] using t
  have p2 := z a b 62 63 64 62 c (by decide) (by decide) hc
  have w2 : Seq Γ (all 63 (all 64 (f a b c 63 64))) := by
    have t := w1.inst c (by simp [allowed,(hc.away 63 (by decide) (by decide)),(hc.away 64 (by decide) (by decide)),p2.1])
    simpa [change,p2.2,substAt,(ha.away 62 (by decide) (by decide)).symm,(hb.away 62 (by decide) (by decide)).symm] using t
  have p3 := z a b c 63 64 63 d (by decide) (by decide) hd
  have w3 : Seq Γ (all 64 (f a b c d 64)) := by
    have t := w2.inst d (by simp [allowed,(hd.away 64 (by decide) (by decide)),p3.1])
    simpa [change,p3.2,substAt,(ha.away 63 (by decide) (by decide)).symm,(hb.away 63 (by decide) (by decide)).symm,(hc.away 63 (by decide) (by decide)).symm] using t
  have p4 := z a b c d 64 64 e (by decide) (by decide) he
  have w4 : Seq Γ (f a b c d e) := by
    have t := w3.inst e (p4.1)
    simpa [change,p4.2,substAt,(ha.away 64 (by decide) (by decide)).symm,(hb.away 64 (by decide) (by decide)).symm,(hc.away 64 (by decide) (by decide)).symm,(hd.away 64 (by decide) (by decide)).symm] using t
  exact w4

theorem queryChange (s a b x y : Nat) (h : 20 ≤ x) :
    (query s a b).change x y = query (substAt x y s) (substAt x y a) (substAt x y b) := by
  have z : 16 ≠ x := by omega
  change (ex 16 (conj (mem 16 s) (op 16 a b))).change x y =
    ex 16 (conj (mem 16 (substAt x y s)) (op 16 (substAt x y a) (substAt x y b)))
  simp only [ex,conj,change,if_neg z,opChange 16 a b x y h]
  simp [substAt,z]

theorem opOk (s a b x y : Nat) (h : Valid y) : (op s a b).allowed x y = true := by
  unfold Valid at h
  have p : 17 ≠ y := by omega
  have q : 18 ≠ y := by omega
  have r : 19 ≠ y := by omega
  simp [op,Restriction.unordered,ex,iff,conj,allowed,p,q,r]

theorem queryOk (s a b x y : Nat) (h : Valid y) : (query s a b).allowed x y = true := by
  have z : 16 ≠ y := by unfold Valid at h; omega
  change (ex 16 (conj (mem 16 s) (op 16 a b))).allowed x y = true
  simp [ex,conj,allowed,z,opOk 16 a b x y h]

theorem tagOk (k c a b x y : Nat) (h : 20 ≤ x) (f : Valid y) :
    (tag k c a b).allowed x y = true := by
  have d : 14 ≠ y := by unfold Valid at f; omega
  have e : 15 ≠ y := by unfold Valid at f; omega
  have u := (vacant y (labelFree k x h)).2
  simp [tag,ex,conj,allowed,e,d,u,opOk 14 a b x y f,opOk c 15 14 x y f]

theorem unitOk (k c a x y : Nat) (h : 20 ≤ x) (f : Valid y) :
    (unaryTag k c a).allowed x y = true := by
  have e : 15 ≠ y := by unfold Valid at f; omega
  have u := (vacant y (labelFree k x h)).2
  simp [unaryTag,ex,conj,allowed,e,u,opOk c 15 a x y f]

theorem mapsChange (s v x y : Nat) (h : 60 ≤ x) :
    (maps s 6 v).change x y = maps (substAt x y s) 6 (substAt x y v) := by
  have h₀ : 20 ≤ x := by omega
  have e : 36 ≠ x := by omega
  have f : 37 ≠ x := by omega
  have g : 38 ≠ x := by omega
  have k : 6 ≠ x := by omega
  simp [maps,Coordinate.total,ex,conj,change,e,f,g,k,opChange 36 37 38 x y h₀,
    queryChange s 36 37 x y h₀,queryChange s 36 38 x y h₀,substAt]

theorem mapsOk (s v x y : Nat) (h : Valid y) : (maps s 6 v).allowed x y = true := by
  have e : 36 ≠ y := by unfold Valid at h; omega
  have f : 37 ≠ y := by unfold Valid at h; omega
  have g : 38 ≠ y := by unfold Valid at h; omega
  simp [maps,Coordinate.total,ex,conj,allowed,e,f,g,opOk 36 37 38 x y h,
    queryOk s 36 37 x y h,queryOk s 36 38 x y h]

theorem offChange (k s t x y : Nat) (h : 60 ≤ x) (j : x ≤ 64) :
    (off k s t).change x y = off (substAt x y k) (substAt x y s) (substAt x y t) := by
  have h₀ : 20 ≤ x := by omega
  have e : 70 ≠ x := by omega
  have f : 71 ≠ x := by omega
  simp [off,conj,change,e,f,queryChange s 70 71 x y h₀,queryChange t 70 71 x y h₀,substAt]

theorem offOk (k s t x y : Nat) (h : Valid y) : (off k s t).allowed x y = true := by
  have e := h.away 70 (by decide) (by decide)
  have f := h.away 71 (by decide) (by decide)
  simp [off,conj,allowed,e,f,queryOk s 70 71 x y h,queryOk t 70 71 x y h]

end LTF.UG3.Arity
