import LTF.B.Recode.Scheme
import LTF.B.FromTape.SourceStable
import LTF.A.ArithmeticNum

/-! The fixed independent embedding body and the exact scheme equation.
Only syntax is evaluated here; the numeral index remains an arbitrary
element of the PA model. -/
namespace LTF.EXPORT.SchemeCode
open LTF.A.Model
open LTF.B (Fm)
open Laver.Arith (Term)

def read : Term 0 → Nat
  | .var i => Fin.elim0 i
  | .num n => n
  | .add s t => read s + read t
  | .mul s t => read s * read t
  | .pow s t => read s ^ read t

def target : Nat :=
  read (LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1) 0)

variable {M : Type} [Ops M] [IsPA M]

theorem read_correct (t : Term 0) :
    val (Fin.elim0 : Fin 0 → M) t = num (read t) := by
  induction t with
  | var i => exact Fin.elim0 i
  | num i => rfl
  | add s t ih jh => rw [val,read,num_add,ih,jh]
  | mul s t ih jh => rw [val,read,num_mul,ih,jh]
  | pow s t ih jh => rw [val,read,num_pow,ih,jh]

namespace Reify
open LaverReflection hiding eqn arr

universe u

structure Builder where
  name : T → Sort u
  out : Z → Sort u
  eqn : ∀ {x y}, name x → name y → out (eqZ x y)
  mem : ∀ {x y}, name x → name y → out (memZ x y)
  neg : ∀ {p}, out p → out (notZ p)
  arr : ∀ {p q}, out p → out q → out (joinZ LaverReflection.impS p q)
  univ : ∀ {p : T → Z}, (∀ x, name x → out (p x)) → out (allZ p)

local infixr:40 " ∧ᵣ " => joinZ LaverReflection.andS

def tailZ (m : T) : Z := ex₃ fun w l r =>
  omegaZ w ∧ᵣ limitZ l ∧ᵣ limitZ r ∧ᵣ memZ w l ∧ᵣ memZ l r ∧ᵣ
  (ex₃ fun V W e => level l V ∧ᵣ level r W ∧ᵣ elementary e V W ∧ᵣ critical e l m)

namespace Builder
variable (kit : Builder.{u})

def conj {p q : Z} (a : kit.out p) (b : kit.out q) :
    kit.out (joinZ LaverReflection.andS p q) := kit.neg (kit.arr a (kit.neg b))
private def disj {p q : Z} (a : kit.out p) (b : kit.out q) :
    kit.out (joinZ LaverReflection.orS p q) := kit.arr (kit.neg a) b
private def equiv {p q : Z} (a : kit.out p) (b : kit.out q) :
    kit.out (joinZ LaverReflection.iffS p q) := kit.conj (kit.arr a b) (kit.arr b a)

def exist {p : T → Z} (a : ∀ x, kit.name x → kit.out (p x)) : kit.out (exZ p) :=
  kit.neg (kit.univ (p := fun x => notZ (p x)) fun x h => kit.neg (a x h))

private def u2 {p : T → T → Z} (a : ∀ x, kit.name x → ∀ y, kit.name y → kit.out (p x y)) :
    kit.out (all₂ p) :=
  kit.univ fun x h => kit.univ (a x h)

private def u3 {p : T → T → T → Z}
    (a : ∀ x, kit.name x → ∀ y, kit.name y → ∀ z, kit.name z → kit.out (p x y z)) :
    kit.out (all₃ p) :=
  kit.univ fun x h => kit.u2 (a x h)

private def e2 {p : T → T → Z} (a : ∀ x, kit.name x → ∀ y, kit.name y → kit.out (p x y)) :
    kit.out (ex₂ p) :=
  kit.exist fun x h => kit.exist (a x h)

def e3 {p : T → T → T → Z}
    (a : ∀ x, kit.name x → ∀ y, kit.name y → ∀ z, kit.name z → kit.out (p x y z)) :
    kit.out (ex₃ p) :=
  kit.exist fun x h => kit.e2 (a x h)

def onS {a : T} {p : T → Z} (A : kit.name a) (h : ∀ x, kit.name x → kit.out (p x)) :
    kit.out (onSet a p) :=
  kit.univ fun x X => kit.arr (kit.mem X A) (h x X)

private def inS {a : T} {p : T → Z} (A : kit.name a) (h : ∀ x, kit.name x → kit.out (p x)) :
    kit.out (inSet a p) :=
  kit.exist fun x X => kit.conj (kit.mem X A) (h x X)

private def subS {a b : T} (A : kit.name a) (B : kit.name b) : kit.out (subSet a b) :=
  kit.onS A fun _ X => kit.mem X B

private def empty {a : T} (A : kit.name a) : kit.out (emptyZ a) :=
  kit.univ fun _ X => kit.neg (kit.mem X A)

def succ {a b : T} (A : kit.name a) (B : kit.name b) : kit.out (succZ a b) :=
  kit.univ fun _ X => kit.equiv (kit.mem X B) (kit.disj (kit.mem X A) (kit.eqn X A))

private def pr {p x y : T} (P : kit.name p) (X : kit.name x) (Y : kit.name y) :
    kit.out (pairZ p x y) :=
  kit.univ fun _ Zt => kit.equiv (kit.mem Zt P) (kit.disj (kit.eqn Zt X) (kit.eqn Zt Y))

private def op {p x y : T} (P : kit.name p) (X : kit.name x) (Y : kit.name y) :
    kit.out (ordered p x y) :=
  kit.e2 fun _ U _ V => kit.conj (kit.pr U X X) (kit.conj (kit.pr V X Y) (kit.pr P U V))

def entry {f x y : T} (F : kit.name f) (X : kit.name x) (Y : kit.name y) :
    kit.out (atZ f x y) :=
  kit.inS F fun _ P => kit.op P X Y

def func {f d : T} (F : kit.name f) (D : kit.name d) : kit.out (functionOn f d) :=
  kit.conj (kit.onS F fun _ P => kit.inS D fun _ X => kit.exist fun _ Y => kit.op P X Y)
    (kit.onS D fun _ X => kit.exist fun _ Y => kit.conj (kit.entry F X Y)
      (kit.univ fun _ U => kit.arr (kit.entry F X U) (kit.eqn Y U)))

def map {f d r : T} (F : kit.name f) (D : kit.name d) (R : kit.name r) : kit.out (maps f d r) :=
  kit.conj (kit.func F D) (kit.u2 fun _ X _ Y => kit.arr (kit.entry F X Y) (kit.mem Y R))

def ind {a : T} (A : kit.name a) : kit.out (inductiveSet a) :=
  kit.conj (kit.inS A fun _ X => kit.empty X) (kit.onS A fun _ X => kit.inS A fun _ Y => kit.succ X Y)

def natural {a : T} (A : kit.name a) : kit.out (natZ a) :=
  kit.univ fun _ X => kit.arr (kit.ind X) (kit.mem A X)

def omegaSet {a : T} (A : kit.name a) : kit.out (omegaZ a) :=
  kit.univ fun _ X => kit.equiv (kit.mem X A) (kit.natural X)

private def trans {a : T} (A : kit.name a) : kit.out (transZ a) :=
  kit.onS A fun _ X => kit.subS X A

def ord {a : T} (A : kit.name a) : kit.out (ordinal a) :=
  kit.conj (kit.trans A) (kit.conj (kit.onS A fun _ X => kit.trans X)
    (kit.onS A fun _ X => kit.onS A fun _ Y => kit.disj (kit.mem X Y) (kit.disj (kit.eqn X Y) (kit.mem Y X))))

def lim {a : T} (A : kit.name a) : kit.out (limitZ a) :=
  kit.conj (kit.ord A) (kit.conj (kit.neg (kit.empty A)) (kit.onS A fun _ X => kit.inS A fun _ Y => kit.mem X Y))

def stage {l v : T} (L : kit.name l) (V : kit.name v) : kit.out (level l v) :=
  kit.e2 fun _ D _ F => kit.conj (kit.succ L D) (kit.conj (kit.func F D) (kit.conj (kit.entry F L V)
    (kit.u2 fun _ I _ A => kit.arr (kit.entry F I A) (kit.univ fun _ X =>
      kit.equiv (kit.mem X A) (kit.inS I fun _ J => kit.exist fun _ B => kit.conj (kit.entry F J B) (kit.subS X B))))))

def fin : (k : Nat) → {x : T} → kit.name x → kit.out (finiteZ k x)
  | 0, _, X => kit.empty X
  | k+1, _, X => kit.exist fun _ Y => kit.conj (fin k Y) (kit.succ Y X)

private def un (k : Nat) {p a : T} (P : kit.name p) (A : kit.name a) :
    kit.out (unaryZ k p a) :=
  kit.exist fun _ U => kit.conj (kit.fin k U) (kit.op P U A)

private def bin (k : Nat) {p a b : T} (P : kit.name p) (A : kit.name a) (B : kit.name b) :
    kit.out (binaryZ k p a b) :=
  kit.exist fun _ U => kit.conj (kit.op U A B) (kit.un k P U)

private def closed {n l : T} (Nn : kit.name n) (L : kit.name l) : kit.out (closedUnder n l) :=
  kit.conj (kit.u3 fun _ I _ J _ P => kit.arr (kit.conj (kit.mem I Nn) (kit.conj (kit.mem J Nn)
    (kit.disj (kit.bin 0 P I J) (kit.bin 1 P I J)))) (kit.mem P L))
  (kit.conj (kit.u2 fun _ A _ P => kit.arr (kit.conj (kit.mem A L) (kit.un 2 P A)) (kit.mem P L))
  (kit.conj (kit.u3 fun _ A _ B _ P => kit.arr (kit.conj (kit.mem A L) (kit.conj (kit.mem B L) (kit.bin 3 P A B))) (kit.mem P L))
    (kit.u3 fun _ I _ A _ P => kit.arr (kit.conj (kit.mem I Nn) (kit.conj (kit.mem A L) (kit.bin 4 P I A))) (kit.mem P L))))

def lang {n l : T} (Nn : kit.name n) (L : kit.name l) : kit.out (language n l) :=
  kit.conj (kit.closed Nn L) (kit.univ fun _ A => kit.arr (kit.closed Nn A) (kit.subS L A))

private def atom {n r s : T} (Nn : kit.name n) (R : kit.name r) (Sx : kit.name s)
    (k : Nat) {rel : T → T → Z}
    (h : ∀ x, kit.name x → ∀ y, kit.name y → kit.out (rel x y)) :
    kit.out (atomClause n r s k rel) :=
  kit.u3 fun _ I _ J _ P => kit.arr (kit.conj (kit.mem I Nn) (kit.conj (kit.mem J Nn) (kit.bin k P I J)))
    (kit.equiv (kit.entry R P Sx) (kit.e2 fun x X y Y => kit.conj (kit.entry Sx I X)
      (kit.conj (kit.entry Sx J Y) (h x X y Y))))

def agree {i s t : T} (I : kit.name i) (Sx : kit.name s) (U : kit.name t) :
    kit.out (agreeExcept i s t) :=
  kit.u2 fun _ J _ X => kit.arr (kit.conj (kit.neg (kit.eqn I J)) (kit.entry Sx J X)) (kit.entry U J X)

def satLang {n v l r : T} (Nn : kit.name n) (V : kit.name v)
    (L : kit.name l) (R : kit.name r) : kit.out (satisfaction n v l r) :=
  kit.conj (kit.onS R fun _ U => kit.inS L fun _ P => kit.exist fun _ Sx =>
          kit.conj (kit.map Sx Nn V) (kit.op U P Sx))
    (kit.univ fun _ Sx => kit.arr (kit.map Sx Nn V)
      (kit.conj (kit.atom Nn R Sx 0 (rel := eqZ) fun _ X _ Y => kit.eqn X Y)
      (kit.conj (kit.atom Nn R Sx 1 (rel := memZ) fun _ X _ Y => kit.mem X Y)
      (kit.conj (kit.u2 fun _ A _ P => kit.arr (kit.conj (kit.mem A L) (kit.un 2 P A))
          (kit.equiv (kit.entry R P Sx) (kit.neg (kit.entry R A Sx))))
      (kit.conj (kit.u3 fun _ A _ B _ P => kit.arr (kit.conj (kit.mem A L) (kit.conj (kit.mem B L) (kit.bin 3 P A B)))
          (kit.equiv (kit.entry R P Sx) (kit.arr (kit.entry R A Sx) (kit.entry R B Sx))))
        (kit.u3 fun _ I _ A _ P => kit.arr (kit.conj (kit.mem I Nn) (kit.conj (kit.mem A L) (kit.bin 4 P I A)))
          (kit.equiv (kit.entry R P Sx) (kit.univ fun _ U =>
            kit.arr (kit.conj (kit.map U Nn V) (kit.agree I Sx U)) (kit.entry R A U)))))))))

private def transPort {e n s t : T} (E : kit.name e) (Nn : kit.name n)
    (Sx : kit.name s) (U : kit.name t) : kit.out (transport e n s t) :=
  kit.onS Nn fun _ I => kit.e2 fun _ X _ Y =>
    kit.conj (kit.entry Sx I X) (kit.conj (kit.entry U I Y) (kit.entry E X Y))

def elem {e v w : T} (E : kit.name e) (V : kit.name v) (W : kit.name w) :
    kit.out (elementary e v w) :=
  kit.conj (kit.map E V W) (kit.univ fun _ Nn => kit.arr (kit.natural Nn)
    (kit.e3 fun _ L _ R _ U => kit.conj (kit.lang Nn L) (kit.conj (kit.satLang Nn V L R)
      (kit.conj (kit.satLang Nn W L U) (kit.univ fun _ Sx => kit.arr (kit.map Sx Nn V)
        (kit.exist fun _ Y => kit.conj (kit.map Y Nn W) (kit.conj (kit.transPort E Nn Sx Y)
          (kit.onS L fun _ P => kit.equiv (kit.entry R P Sx) (kit.entry U P Y)))))))))

def crit {e l m : T} (E : kit.name e) (L : kit.name l) (M : kit.name m) :
    kit.out (critical e l m) :=
  kit.e2 fun _ D _ U => kit.conj (kit.succ M D) (kit.conj (kit.map U D L)
    (kit.conj (kit.e2 fun _ O _ A => kit.conj (kit.empty O) (kit.conj (kit.entry U O A) (kit.conj (kit.ord A)
      (kit.conj (kit.neg (kit.entry E A A)) (kit.onS A fun _ B => kit.entry E B B)))))
      (kit.onS M fun _ I => kit.e3 fun _ J _ X _ Y => kit.conj (kit.succ I J)
        (kit.conj (kit.entry U I X) (kit.conj (kit.entry U J Y) (kit.entry E X Y))))))

def embed {m : T} (M : kit.name m) : kit.out (LaverReflection.embedding m) :=
  kit.conj (kit.natural M) (kit.e3 fun _ W _ L _ R => kit.conj (kit.omegaSet W) (kit.conj (kit.lim L)
    (kit.conj (kit.lim R) (kit.conj (kit.mem W L) (kit.conj (kit.mem L R)
      (kit.e3 fun _ V _ B _ E => kit.conj (kit.stage L V) (kit.conj (kit.stage R B)
        (kit.conj (kit.elem E V B) (kit.crit E L M)))))))))

def tail {m : T} (M : kit.name m) : kit.out (tailZ m) :=
  kit.e3 fun _ W _ L _ R => kit.conj (kit.omegaSet W) (kit.conj (kit.lim L)
    (kit.conj (kit.lim R) (kit.conj (kit.mem W L) (kit.conj (kit.mem L R)
      (kit.e3 fun _ V _ B _ E => kit.conj (kit.stage L V) (kit.conj (kit.stage R B)
        (kit.conj (kit.elem E V B) (kit.crit E L M))))))))

end Builder

def Exact (p : Z) := ∀ i : T, {f : Fm // f.code = read (p i 0)}

def syntaxKit : Builder.{1} where
  name := fun _ => Unit
  out := Exact
  eqn := by
    intro x y _ _ i
    exact ⟨.eq (read (x 0)) (read (y 0)),rfl⟩
  mem := by
    intro x y _ _ i
    exact ⟨.mem (read (x 0)) (read (y 0)),rfl⟩
  neg := by
    intro p a i
    refine ⟨.neg (a i).val,?_⟩
    rw [Fm.code,(a i).property] <;> rfl
  arr := by
    intro p q a b i
    refine ⟨.imp (a i).val (b i).val,?_⟩
    rw [Fm.code,(a i).property,(b i).property] <;> rfl
  univ := by
    intro p a i
    refine ⟨.all (read (i 0)) (a i () (inc i)).val,?_⟩
    rw [Fm.code,(a i () (inc i)).property] <;> rfl


def embeddingFormula : Exact (LaverReflection.embedding (N 0)) :=
  syntaxKit.embed (m := N 0) ()

def body : LTF.B.Fm := (embeddingFormula (N 1)).val

theorem body_code : body.code = target :=
  (embeddingFormula (N 1)).property

end Reify

open LTF.B.Recode

theorem embedding_num :
    (LTF.B.FromTape.Source.embeddingCode : M) = num Reify.body.code := by
  rw [Reify.body_code]
  exact read_correct _

theorem embedding_value {n : Nat} (ρ : Fin n → M) :
    val ρ (LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1) n) =
      num Reify.body.code := by
  exact (LTF.B.FromTape.Source.Stability.embed (LTF.B.FromTape.Source.Stability.num 0) _
    (LTF.B.FromTape.Source.Stability.num 1) M ρ).trans embedding_num

/-- The formula used by the independent numeral rule, at this same u. -/
def independentInstance (u : M) : M :=
  exAnd (num 0) u (num Reify.body.code)

theorem equation (u : M) : SchemeEquation u (independentInstance u) := by
  intro ρ hu hv
  change ρ 2 = exAnd (num 0) (ρ 0)
    (val ρ (LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1) 13))
  simp only [embedding_value,hu,hv,independentInstance]

/-- B's packed axiom has its implication directly under the binder. -/
theorem packed_value {n : Nat} (ρ : Fin n → M) (a : Term n) :
    val ρ (LTF.B.Internal.packT 0 a (.num LTF.B.embedding.body.code)) =
      notCode (universal (num 0)
        (arrow (val ρ a) (notCode (num LTF.B.embedding.body.code)))) := rfl

#check equation
#print axioms equation
#print axioms embedding_value

end LTF.EXPORT.SchemeCode
