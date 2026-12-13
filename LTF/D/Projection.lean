import LTF.D.ProjectOne

/-! The two tables and their related addresses. Every quantifier in
the projection argument ranges over arithmetic terms in PA. -/
namespace LTF.D.Internal.Projection

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step

variable {n m : Nat} {Γ : Context n}

structure Tables (n : Nat) where
  d : Term n
  D : Term n
  M : Term n
  N : Term n

structure Address (n : Nat) where
  lo : Term n
  hi : Term n

def Tables.sub (t : Tables n) (σ : Laver.Arith.Sub n m) : Tables m :=
  ⟨t.d.sub σ, t.D.sub σ, t.M.sub σ, t.N.sub σ⟩
def Tables.lift (t : Tables n) : Tables (n+1) :=
  ⟨t.d.lift, t.D.lift, t.M.lift, t.N.lift⟩
def Address.sub (a : Address n) (σ : Laver.Arith.Sub n m) : Address m :=
  ⟨a.lo.sub σ, a.hi.sub σ⟩
def Address.lift (a : Address n) : Address (n+1) := ⟨a.lo.lift, a.hi.lift⟩
def one : Address n := ⟨num 1, num 1⟩

def ground (t : Tables n) : Form n :=
  .and (valid t.d t.M) (.and (valid t.D t.N)
    (.and (.lt (num 1) t.d) (.and (.lt (num 1) t.D) (dividesF t.d t.D))))

def link (t : Tables n) (a : Address n) : Form n :=
  .and (.lt a.lo t.d) (.and (.lt a.hi t.D) (residue t.d a.hi a.lo))

def cells (t : Tables n) (a b x : Address n) : Form n :=
  .and (link t x) (.and (C t.d t.M a.lo b.lo x.lo) (C t.D t.N a.hi b.hi x.hi))

def upper (t : Tables n) (a b : Address n) (x : Term n) : Form n :=
  .ex (cells t.lift a.lift b.lift ⟨x.lift, var 0⟩)

def product (t : Tables n) (a b : Address n) : Form n :=
  .ex (upper t.lift a.lift b.lift (var 0))

def located (t : Tables n) (a b : Address n) := Form.and (link t b) (product t a b)
def column (t : Tables n) (a : Address n) (B : Term n) : Form n :=
  .ex (located t.lift a.lift ⟨var 0, B.lift⟩)

def stripe (t : Tables n) (a : Address n) :=
  below t.D (column t.lift a.lift (var 0))

def row (t : Tables n) (A : Term n) : Form n :=
  .all (.imp (link t.lift ⟨var 0, A.lift⟩) (stripe t.lift ⟨var 0, A.lift⟩))

def frame (t : Tables n) (a : Address n) :=
  Form.and (ground t) (.and (link t a) (above t.D a.hi (row t.lift (var 0))))

theorem tableUp (t : Tables n) (σ : Laver.Arith.Sub n m) :
    t.lift.sub σ.up = (t.sub σ).lift := by
  simp only [Tables.lift, Tables.sub, upTerm]

theorem addressUp (a : Address n) (σ : Laver.Arith.Sub n m) :
    a.lift.sub σ.up = (a.sub σ).lift := by
  simp only [Address.lift, Address.sub, upTerm]

theorem tablePlug (t : Tables n) (x : Term n) : t.lift.sub (Sub.plug x) = t := by
  simp only [Tables.lift, Tables.sub, unplug]

theorem addressPlug (a : Address n) (x : Term n) : a.lift.sub (Sub.plug x) = a := by
  simp only [Address.lift, Address.sub, unplug]

theorem tableShift (t : Tables n) : t.sub (Sub.shift n) = t.lift := by
  simp only [Tables.lift, Tables.sub, shiftEq]

theorem addressShift (a : Address n) : a.sub (Sub.shift n) = a.lift := by
  simp only [Address.lift, Address.sub, shiftEq]

theorem linkSub (t : Tables n) (a : Address n) (σ : Laver.Arith.Sub n m) :
    (link t a).sub σ = link (t.sub σ) (a.sub σ) := by
  simp only [link, Form.and, Form.sub, residueSub, Tables.sub, Address.sub]

theorem cellsSub (t : Tables n) (a b x : Address n) (σ : Laver.Arith.Sub n m) :
    (cells t a b x).sub σ = cells (t.sub σ) (a.sub σ) (b.sub σ) (x.sub σ) := by
  simp only [cells, Form.and, Form.sub, linkSub, entrySub, Tables.sub, Address.sub]

theorem upperSub (t : Tables n) (a b : Address n) (x : Term n) (σ : Laver.Arith.Sub n m) :
    (upper t a b x).sub σ = upper (t.sub σ) (a.sub σ) (b.sub σ) (x.sub σ) := by
  simp only [upper, Form.ex, Form.sub, cellsSub, tableUp, addressUp]
  simp only [Address.sub, Term.sub, upTerm] <;> rfl

theorem productSub (t : Tables n) (a b : Address n) (σ : Laver.Arith.Sub n m) :
    (product t a b).sub σ = product (t.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [product, Form.ex, Form.sub, upperSub, tableUp, addressUp, Term.sub] <;> rfl

theorem locatedSub (t : Tables n) (a b : Address n) (σ : Laver.Arith.Sub n m) :
    (located t a b).sub σ = located (t.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [located, Form.and, Form.sub, linkSub, productSub]

theorem columnSub (t : Tables n) (a : Address n) (B : Term n) (σ : Laver.Arith.Sub n m) :
    (column t a B).sub σ = column (t.sub σ) (a.sub σ) (B.sub σ) := by
  simp only [column, Form.ex, Form.sub, locatedSub, tableUp, addressUp]
  simp only [Address.sub, Term.sub, upTerm] <;> rfl

theorem stripeSub (t : Tables n) (a : Address n) (σ : Laver.Arith.Sub n m) :
    (stripe t a).sub σ = stripe (t.sub σ) (a.sub σ) := by
  simp only [stripe, below, Form.sub, columnSub, upTerm, tableUp, addressUp, Term.sub] <;> rfl

theorem rowSub (t : Tables n) (A : Term n) (σ : Laver.Arith.Sub n m) :
    (row t A).sub σ = row (t.sub σ) (A.sub σ) := by
  simp only [row, Form.sub, linkSub, stripeSub, tableUp]
  simp only [Address.sub, Term.sub, upTerm] <;> rfl

theorem shiftGround {t : Tables n} (h : Proof Γ (ground t)) :
    Proof (raiseCtx Γ) (ground t.lift) := by
  have k : Proof (raiseCtx Γ) (dividesF t.d t.D).lift := shiftProof h.snd.snd.snd.snd
  rw [divLift] at k
  exact .pair (validLift h.fst) (.pair (validLift h.snd.fst)
    (.pair (shiftLess h.snd.snd.fst) (.pair (shiftLess h.snd.snd.snd.fst) k)))

theorem shiftFrame {t : Tables n} {a : Address n} (h : Proof Γ (frame t a)) :
    Proof (raiseCtx Γ) (frame t.lift a.lift) := by
  have r : Proof Γ (above t.D a.hi (row t.lift (var 0))) := h.snd.snd
  have v := shiftProof r
  simp only [above, below, Form.lift, Form.sub, rowSub, tableUp, tableShift, Term.sub,
    upTerm, shiftEq] at v
  have k : Proof (raiseCtx Γ) (link t a).lift := shiftProof h.snd.fst
  simp only [Form.lift, linkSub, tableShift, addressShift] at k
  exact .pair (shiftGround h.fst) (.pair k v)

end LTF.D.Internal.Projection
