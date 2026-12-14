import LTF.B.FromTape.SourceRows

/-! Evaluating a closed builder in the address context has the same
effect as evaluating it with the empty assignment. Keep the constructors
symbolic, in particular for the large fixed embedding matrix. -/
namespace LTF.B.FromTape.Source
open LTF.A.Model
open LaverReflection hiding equal member negS impS allS andS orS iffS exS eqn arr

def Stable (t : T) : Prop :=
  ∀ (M : Type) [Ops M] {n : Nat} (e : Fin n → M), val e (t n) = closedCode t

def Template (p : Z) : Prop := ∀ i : T, Stable i → Stable (p i)

namespace Stability

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

theorem num (i : Nat) : Stable (N i) := by
  intro M inst n e
  rfl

private theorem incStable {i : T} (a : Stable i) : Stable (inc i) := by
  intro M inst n e
  exact congrArg S (a M e)

private theorem eqn {x y : T} (a : Stable x) (b : Stable y) : Template (eqZ x y) := by
  intro _ _ M inst n e
  exact congr2 equal (a M e) (b M e)

private theorem mem {x y : T} (a : Stable x) (b : Stable y) : Template (memZ x y) := by
  intro _ _ M inst n e
  exact congr2 member (a M e) (b M e)

private theorem neg {p : Z} (a : Template p) : Template (notZ p) := by
  intro i hi M inst n e
  exact congrArg negS (a i hi M e)

private theorem conj {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.andS p q) := by
  intro i hi M inst n e
  exact congr2 andS (a i hi M e) (b i hi M e)

private theorem disj {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.orS p q) := by
  intro i hi M inst n e
  exact congr2 orS (a i hi M e) (b i hi M e)

private theorem arr {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.impS p q) := by
  intro i hi M inst n e
  exact congr2 impS (a i hi M e) (b i hi M e)

private theorem equiv {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.iffS p q) := by
  intro i hi M inst n e
  exact congr2 iffS (a i hi M e) (b i hi M e)

private theorem univ {p : T → Z} (a : ∀ x, Stable x → Template (p x)) : Template (allZ p) := by
  intro i hi M inst n e
  exact congr2 allS (hi M e) (a i hi _ (incStable hi) M e)

private theorem exist {p : T → Z} (a : ∀ x, Stable x → Template (p x)) : Template (exZ p) := by
  intro i hi M inst n e
  exact congr2 exS (hi M e) (a i hi _ (incStable hi) M e)

private theorem u2 {p : T → T → Z} (a : ∀ x, Stable x → ∀ y, Stable y → Template (p x y)) :
    Template (all₂ p) :=
  univ fun x h => univ (a x h)

private theorem u3 {p : T → T → T → Z}
    (a : ∀ x, Stable x → ∀ y, Stable y → ∀ z, Stable z → Template (p x y z)) :
    Template (all₃ p) :=
  univ fun x h => u2 (a x h)

private theorem e2 {p : T → T → Z} (a : ∀ x, Stable x → ∀ y, Stable y → Template (p x y)) :
    Template (ex₂ p) :=
  exist fun x h => exist (a x h)

private theorem e3 {p : T → T → T → Z}
    (a : ∀ x, Stable x → ∀ y, Stable y → ∀ z, Stable z → Template (p x y z)) :
    Template (ex₃ p) :=
  exist fun x h => e2 (a x h)

private theorem onS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (onSet a p) :=
  univ fun x X => arr (mem X A) (h x X)

private theorem inS {a : T} {p : T → Z} (A : Stable a) (h : ∀ x, Stable x → Template (p x)) :
    Template (inSet a p) :=
  exist fun x X => conj (mem X A) (h x X)

private theorem subS {a b : T} (A : Stable a) (B : Stable b) : Template (subSet a b) :=
  onS A fun _ X => mem X B

private theorem empty {a : T} (A : Stable a) : Template (emptyZ a) :=
  univ fun _ X => neg (mem X A)

private theorem succ {a b : T} (A : Stable a) (B : Stable b) : Template (succZ a b) :=
  univ fun _ X => equiv (mem X B) (disj (mem X A) (eqn X A))

private theorem pr {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (pairZ p x y) :=
  univ fun _ Zt => equiv (mem Zt P) (disj (eqn Zt X) (eqn Zt Y))

private theorem op {p x y : T} (P : Stable p) (X : Stable x) (Y : Stable y) :
    Template (ordered p x y) :=
  e2 fun _ U _ V => conj (pr U X X) (conj (pr V X Y) (pr P U V))

private theorem entry {f x y : T} (F : Stable f) (X : Stable x) (Y : Stable y) :
    Template (atZ f x y) :=
  inS F fun _ P => op P X Y

theorem func {f d : T} (F : Stable f) (D : Stable d) : Template (functionOn f d) :=
  conj (onS F fun _ P => inS D fun _ X => exist fun _ Y => op P X Y)
    (onS D fun _ X => exist fun _ Y => conj (entry F X Y)
      (univ fun _ U => arr (entry F X U) (eqn Y U)))

theorem map {f d r : T} (F : Stable f) (D : Stable d) (R : Stable r) : Template (maps f d r) :=
  conj (func F D) (u2 fun _ X _ Y => arr (entry F X Y) (mem Y R))

theorem ind {a : T} (A : Stable a) : Template (inductiveSet a) :=
  conj (inS A fun _ X => empty X) (onS A fun _ X => inS A fun _ Y => succ X Y)

theorem natural {a : T} (A : Stable a) : Template (natZ a) :=
  univ fun _ X => arr (ind X) (mem A X)

private theorem omegaSet {a : T} (A : Stable a) : Template (omegaZ a) :=
  univ fun _ X => equiv (mem X A) (natural X)

private theorem trans {a : T} (A : Stable a) : Template (transZ a) :=
  onS A fun _ X => subS X A

private theorem ord {a : T} (A : Stable a) : Template (ordinal a) :=
  conj (trans A) (conj (onS A fun _ X => trans X)
    (onS A fun _ X => onS A fun _ Y => disj (mem X Y) (disj (eqn X Y) (mem Y X))))

private theorem lim {a : T} (A : Stable a) : Template (limitZ a) :=
  conj (ord A) (conj (neg (empty A)) (onS A fun _ X => inS A fun _ Y => mem X Y))

private theorem stage {l v : T} (L : Stable l) (V : Stable v) : Template (level l v) :=
  e2 fun _ D _ F => conj (succ L D) (conj (func F D) (conj (entry F L V)
    (u2 fun _ I _ A => arr (entry F I A) (univ fun _ X =>
      equiv (mem X A) (inS I fun _ J => exist fun _ B => conj (entry F J B) (subS X B))))))

private theorem fin (k : Nat) {x : T} (X : Stable x) : Template (finiteZ k x) := by
  induction k generalizing x with
  | zero => exact empty X
  | succ k ih => exact exist fun _ Y => conj (ih Y) (succ Y X)

private theorem un (k : Nat) {p a : T} (P : Stable p) (A : Stable a) :
    Template (unaryZ k p a) :=
  exist fun _ U => conj (fin k U) (op P U A)

private theorem bin (k : Nat) {p a b : T} (P : Stable p) (A : Stable a) (B : Stable b) :
    Template (binaryZ k p a b) :=
  exist fun _ U => conj (op U A B) (un k P U)

private theorem closed {n l : T} (Nn : Stable n) (L : Stable l) : Template (closedUnder n l) :=
  conj (u3 fun _ I _ J _ P => arr (conj (mem I Nn) (conj (mem J Nn)
    (disj (bin 0 P I J) (bin 1 P I J)))) (mem P L))
  (conj (u2 fun _ A _ P => arr (conj (mem A L) (un 2 P A)) (mem P L))
  (conj (u3 fun _ A _ B _ P => arr (conj (mem A L) (conj (mem B L) (bin 3 P A B))) (mem P L))
    (u3 fun _ I _ A _ P => arr (conj (mem I Nn) (conj (mem A L) (bin 4 P I A))) (mem P L))))

private theorem lang {n l : T} (Nn : Stable n) (L : Stable l) : Template (language n l) :=
  conj (closed Nn L) (univ fun _ A => arr (closed Nn A) (subS L A))

private theorem atom {n r s : T} (Nn : Stable n) (R : Stable r) (Sx : Stable s)
    (k : Nat) {rel : T → T → Z}
    (h : ∀ x, Stable x → ∀ y, Stable y → Template (rel x y)) :
    Template (atomClause n r s k rel) :=
  u3 fun _ I _ J _ P => arr (conj (mem I Nn) (conj (mem J Nn) (bin k P I J)))
    (equiv (entry R P Sx) (e2 fun x X y Y => conj (entry Sx I X)
      (conj (entry Sx J Y) (h x X y Y))))

private theorem agree {i s t : T} (I : Stable i) (Sx : Stable s) (U : Stable t) :
    Template (agreeExcept i s t) :=
  u2 fun _ J _ X => arr (conj (neg (eqn I J)) (entry Sx J X)) (entry U J X)

private theorem satLang {n v l r : T} (Nn : Stable n) (V : Stable v)
    (L : Stable l) (R : Stable r) : Template (satisfaction n v l r) :=
  conj (onS R fun _ U => inS L fun _ P => exist fun _ Sx =>
          conj (map Sx Nn V) (op U P Sx))
    (univ fun _ Sx => arr (map Sx Nn V)
      (conj (atom Nn R Sx 0 (rel := eqZ) fun _ X _ Y => eqn X Y)
      (conj (atom Nn R Sx 1 (rel := memZ) fun _ X _ Y => mem X Y)
      (conj (u2 fun _ A _ P => arr (conj (mem A L) (un 2 P A))
          (equiv (entry R P Sx) (neg (entry R A Sx))))
      (conj (u3 fun _ A _ B _ P => arr (conj (mem A L) (conj (mem B L) (bin 3 P A B)))
          (equiv (entry R P Sx) (arr (entry R A Sx) (entry R B Sx))))
        (u3 fun _ I _ A _ P => arr (conj (mem I Nn) (conj (mem A L) (bin 4 P I A)))
          (equiv (entry R P Sx) (univ fun _ U =>
            arr (conj (map U Nn V) (agree I Sx U)) (entry R A U)))))))))

private theorem transPort {e n s t : T} (E : Stable e) (Nn : Stable n)
    (Sx : Stable s) (U : Stable t) : Template (transport e n s t) :=
  onS Nn fun _ I => e2 fun _ X _ Y =>
    conj (entry Sx I X) (conj (entry U I Y) (entry E X Y))

private theorem elem {e v w : T} (E : Stable e) (V : Stable v) (W : Stable w) :
    Template (elementary e v w) :=
  conj (map E V W) (univ fun _ Nn => arr (natural Nn)
    (e3 fun _ L _ R _ U => conj (lang Nn L) (conj (satLang Nn V L R)
      (conj (satLang Nn W L U) (univ fun _ Sx => arr (map Sx Nn V)
        (exist fun _ Y => conj (map Y Nn W) (conj (transPort E Nn Sx Y)
          (onS L fun _ P => equiv (entry R P Sx) (entry U P Y)))))))))

private theorem crit {e l m : T} (E : Stable e) (L : Stable l) (M : Stable m) :
    Template (critical e l m) :=
  e2 fun _ D _ U => conj (succ M D) (conj (map U D L)
    (conj (e2 fun _ O _ A => conj (empty O) (conj (entry U O A) (conj (ord A)
      (conj (neg (entry E A A)) (onS A fun _ B => entry E B B)))))
      (onS M fun _ I => e3 fun _ J _ X _ Y => conj (succ I J)
        (conj (entry U I X) (conj (entry U J Y) (entry E X Y))))))

theorem embed {m : T} (M : Stable m) : Template (LaverReflection.embedding m) :=
  conj (natural M) (e3 fun _ W _ L _ R => conj (omegaSet W) (conj (lim L)
    (conj (lim R) (conj (mem W L) (conj (mem L R)
      (e3 fun _ V _ B _ E => conj (stage L V) (conj (stage R B)
        (conj (elem E V B) (crit E L M)))))))))

theorem fixed (z : Z) (h : z ∈ fixedZF) : Template z := by
  simp only [fixedZF, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact u2 fun _ A _ B => arr (univ fun _ X => equiv (mem X A) (mem X B)) (eqn A B)
  · exact exist fun _ A => empty A
  · exact u2 fun _ X _ Y => exist fun _ P => pr P X Y
  · exact univ fun _ A => exist fun _ U => univ fun _ X =>
      equiv (mem X U) (inS A fun _ B => mem X B)
  · exact univ fun _ A => exist fun _ P => univ fun _ X => equiv (mem X P) (subS X A)
  · exact exist fun _ A => ind A
  · exact univ fun _ A => arr (neg (empty A))
      (inS A fun _ X => onS X fun _ Y => neg (mem Y A))

end Stability
end LTF.B.FromTape.Source
