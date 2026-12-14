import LTF.UG3.NodeTable

/-! Change an auxiliary bound name to any sufficiently fresh name.
    The templates apply to both universal and existential tests. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Ordered (op)

def Auxiliary (x : Nat) := x = 56 ∨ x = 57 ∨ 80 ≤ x

theorem queryHigh (s a b x y : Nat) (h : 20 ≤ y) : (query s a b).allowed x y = true := by
  have z : 16 ≠ y := by omega
  change (ex 16 (conj (mem 16 s) (op 16 a b))).allowed x y = true
  simp [ex,conj,allowed,z,opAllowed 16 a b x y h]

theorem mapSub (s v x y : Nat) (h : Auxiliary x) :
    (maps s 6 v).change x y = maps (substAt x y s) 6 (substAt x y v) := by
  unfold Auxiliary at h
  have h₀ : 20 ≤ x := by omega
  have e : 36 ≠ x := by omega
  have f : 37 ≠ x := by omega
  have g : 38 ≠ x := by omega
  have k : 6 ≠ x := by omega
  simp [maps,Coordinate.total,ex,conj,change,e,f,g,k,opChange 36 37 38 x y h₀,
    queryChange s 36 37 x y h₀,queryChange s 36 38 x y h₀,substAt]

theorem mapPermits (s v x y : Nat) (h : Auxiliary y) : (maps s 6 v).allowed x y = true := by
  have e : 36 ≠ y := by unfold Auxiliary at h; omega
  have f : 37 ≠ y := by unfold Auxiliary at h; omega
  have g : 38 ≠ y := by unfold Auxiliary at h; omega
  have l : 20 ≤ y := by unfold Auxiliary at h; omega
  simp [maps,Coordinate.total,ex,conj,allowed,e,f,g,opAllowed 36 37 38 x y l,
    queryHigh s 36 37 x y l,queryHigh s 36 38 x y l]

theorem offSub (k s t x y : Nat) (h : Auxiliary x) :
    (off k s t).change x y = off (substAt x y k) (substAt x y s) (substAt x y t) := by
  unfold Auxiliary at h
  have h₀ : 20 ≤ x := by omega
  have e : 70 ≠ x := by omega
  have f : 71 ≠ x := by omega
  simp [off,conj,change,e,f,queryChange s 70 71 x y h₀,queryChange t 70 71 x y h₀,substAt]

theorem offPermits (k s t x y : Nat) (h : Auxiliary y) : (off k s t).allowed x y = true := by
  have e : 70 ≠ y := by unfold Auxiliary at h; omega
  have f : 71 ≠ y := by unfold Auxiliary at h; omega
  have l : 20 ≤ y := by unfold Auxiliary at h; omega
  simp [off,conj,allowed,e,f,queryHigh s 70 71 x y l,queryHigh t 70 71 x y l]


theorem queryFree {s a b x : Nat} (f : 20 ≤ x) (e : x ≠ s) (u : x ≠ a) (v : x ≠ b) :
    (query s a b).occurs x = false := by
  have z : x ≠ 16 := by omega
  change (ex 16 (conj (mem 16 s) (op 16 a b))).occurs x = false
  simp [ex,conj,occurs,z,e,opFree f z u v]

theorem mapFree {s v x : Nat} (f : Auxiliary x) (e : x ≠ s) (u : x ≠ v) :
    (maps s 6 v).occurs x = false := by
  unfold Auxiliary at f
  have l : 20 ≤ x := by omega
  have a : x ≠ 36 := by omega
  have b : x ≠ 37 := by omega
  have c : x ≠ 38 := by omega
  have d : x ≠ 6 := by omega
  simp [maps,Coordinate.total,ex,conj,occurs,a,b,c,d,e,u,
    opFree l a b c,queryFree l e a b,queryFree l e a c]

theorem offFree {k s t x : Nat} (f : Auxiliary x) (e : x ≠ k) (u : x ≠ s) (v : x ≠ t) :
    (off k s t).occurs x = false := by
  unfold Auxiliary at f
  have l : 20 ≤ x := by omega
  have a : x ≠ 70 := by omega
  have b : x ≠ 71 := by omega
  simp [off,conj,occurs,a,e,queryFree l u a b,queryFree l v a b]

variable {Γ : List Formula} {s k v r c x y : Nat}

/-- The updated assignment and its additional coordinate. -/
def branch (v s k y t : Nat) := conj (maps t 6 v)
  (conj (off k s t) (query t k y))

def push (v : Nat) : Template := fun s k y _ _ =>
  imp (conj (maps s 6 v) (conj (mem k 6) (mem y v))) (ex 57 (branch v s k y 57))
def pull (v : Nat) : Template := fun t k _ _ _ =>
  imp (mem k 6) (imp (maps t 6 v) (ex 56 (conj (mem 56 v) (query t k 56))))
def sameOutside : Template := fun s t k a y =>
  imp (off k s t) (imp (neg (eq a k)) (imp (query s a y) (query t a y)))

theorem pushUniform (hv : v < 10) : Uniform (push v) := by
  intro s k i d e x y hx h hy
  have f : 20 ≤ x := by omega
  have a : 57 ≠ x := by omega
  have b : 6 ≠ x := by omega
  have c : v ≠ x := by omega
  have n := hy.away 57 (by decide) (by decide)
  constructor
  · simp [push,branch,ex,conj,allowed,n,offOk k s 57 x y hy,
      mapsOk s v x y hy,mapsOk 57 v x y hy,queryOk 57 k i x y hy]
  · simp [push,branch,ex,conj,change,a,b,c,offChange k s 57 x y hx h,
      mapsChange s v x y hx,mapsChange 57 v x y hx,queryChange 57 k i x y f,substAt]

theorem pullUniform (hv : v < 10) : Uniform (pull v) := by
  intro s k i d e x y hx h hy
  have f : 20 ≤ x := by omega
  have a : 56 ≠ x := by omega
  have b : 6 ≠ x := by omega
  have c : v ≠ x := by omega
  have n := hy.away 56 (by decide) (by decide)
  constructor
  · simp [pull,ex,conj,allowed,n,mapsOk s v x y hy,queryOk s k 56 x y hy]
  · simp [pull,ex,conj,change,a,b,c,mapsChange s v x y hx,queryChange s k 56 x y f,substAt]

theorem sameUniform : Uniform sameOutside := by
  intro s t k a i x y hx h hy
  have f : 20 ≤ x := by omega
  constructor
  · simp [sameOutside,allowed,offOk k s t x y hy,queryOk s a i x y hy,queryOk t a i x y hy]
  · simp [sameOutside,change,offChange k s t x y hx h,queryChange s a i x y f,
      queryChange t a i x y f,substAt]

def sameProof : Tree (calls sameOutside) := by
  let Γ := [query 60 63 64,neg (eq 63 62),off 62 60 61]
  have h : Seq Γ (off 62 60 61) := Seq.top.weak.weak
  have k : Seq Γ (imp (conj (neg (eq 63 62)) (query 60 63 64)) (query 61 63 64)) :=
    (h.inst 63 (by decide)).inst 64 (by decide)
  have m := k.mp (Seq.pair Seq.top.weak Seq.top)
  exact .generalize 60 (.generalize 61 (.generalize 62 (.generalize 63
    (.generalize 64 m.intro.intro.intro.proof))))

end LTF.UG3.Arity
