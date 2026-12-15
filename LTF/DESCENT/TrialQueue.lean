import LTF.DESCENT.TrialInstall
import LTF.TOP2.LanguagePriceSigns
import LTF.TOP3.OrbitLogic

/-! At index pair q e ask for the sign of the original code q
on the reindexed assignment e. A negative universal must provide
a negative body at the designated name fresh (pair q e). It is
unnecessary to convert q to a metatheoretic formula or put its
syntactic substitution in another proof tape. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}
open LTF.LA2.Checker (quant)
open LTF.TOP2
variable {A : M → Sign (frame L p d)}

def Binder (q : M) := ∃ i c, q = quant i c

def yes (A : M → Sign (frame L p d)) (a : M) (w : Scene L p d) :=
  ∀ q e, a = pair q e → (A q).pos (atEnv e w)

def no (A : M → Sign (frame L p d)) (a : M) (w : Scene L p d) :=
  ∃ q e, a = pair q e ∧ (A q).neg (atEnv e w)

def ask (A : M → Sign (frame L p d)) (a : M) (w : Scene L p d) :=
  (∃ q e, a = pair q e ∧ ¬ Binder q ∧ (A q).neg (atEnv e w)) ∨
  ∃ i q e f, a = pair (quant i q) e ∧ Change e i (fresh a) f ∧ (A q).neg (atEnv f w)

theorem yesAt : yes A (pair q e) w ↔ (A q).pos (atEnv e w) := by
  refine ⟨fun h => h _ _ rfl,?_⟩
  intro h r f g
  obtain ⟨rfl,rfl⟩ := pair_inj g
  exact h

theorem noAt : no A (pair q e) w ↔ (A q).neg (atEnv e w) := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨r,f,g,t⟩
  obtain ⟨rfl,rfl⟩ := pair_inj g
  exact t

theorem askAt (h : ¬ Binder q) : ask A (pair q e) w ↔ (A q).neg (atEnv e w) := by
  refine ⟨?_,fun t => .inl ⟨_,_,rfl,h,t⟩⟩
  rintro (⟨r,f,g,_,t⟩|⟨i,c,x,_,g,_⟩)
  · obtain ⟨rfl,rfl⟩ := pair_inj g
    exact t
  exact (h ⟨i,c,(pair_inj g).1⟩).elim

theorem quantInj (g : quant j c = quant i q) : j = i ∧ c = q :=
  ⟨(pair_inj (pair_inj g).2).1,(pair_inj (pair_inj (pair_inj g).2).2).1⟩

theorem askBinder :
    ask A (pair (quant i q) e) w ↔
      ∃ f, Change e i (fresh (pair (quant i q) e)) f ∧ (A q).neg (atEnv f w) := by
  refine ⟨?_,fun ⟨f,g,t⟩ => .inr ⟨i,q,e,f,rfl,g,t⟩⟩
  rintro (⟨r,f,g,t,_⟩|⟨j,c,x,f,g,a,t⟩)
  · exact (t ⟨i,q,(pair_inj g).1.symm⟩).elim
  obtain ⟨p,rfl⟩ := pair_inj g
  obtain ⟨rfl,rfl⟩ := quantInj p
  exact ⟨_,a,t⟩

theorem noClash (A : M → Sign (frame L p d)) : Price.Exclusive (yes A) (no A) k := by
  rintro a _ w pos ⟨q,e,rfl,neg⟩
  exact (A q).reject.clash (yesAt.mp pos) neg

def kept (A : M → Sign (frame L p d)) := Price.Prefix (fun _ => True) (yes A) (ask A)

theorem moveAsk (h : ∀ q e, (A q).neg (atEnv e w) → (A q).neg (atEnv e z)) :
    ask A a w → ask A a z := by
  rintro (⟨q,e,rfl,t,f⟩|⟨i,q,e,f,rfl,t,g⟩)
  · exact .inl ⟨q,e,rfl,t,h _ _ f⟩
  exact .inr ⟨i,q,e,f,rfl,t,h _ _ g⟩

theorem moveKept
    (hp : ∀ q e, (A q).pos (atEnv e w) → (A q).pos (atEnv e z))
    (hn : ∀ q e, (A q).neg (atEnv e w) → (A q).neg (atEnv e z)) :
    kept A a w → kept A a z := by
  intro t
  refine ⟨trivial,fun i h => (t.2 i h).imp ?_ (moveAsk hn)⟩
  exact fun l q e eq => hp _ _ (l q e eq)

noncomputable def prior (A : M → Sign (frame L p d)) (a : M) : Test (frame L p d) where
  holds := kept A a
  stable h := moveKept (fun q e => (A q).pos.stable (atStep e h))
    (fun q e => (A q).neg.stable (atStep e h))
  cov h := moveKept (fun q e => (A q).pos.cov (atMove e h))
    (fun q e => (A q).neg.cov (atMove e h))

theorem keptOff (l : lt (fresh a) d) (step : (Env.edit p d).under (fresh a) w z)
    (t : kept A a w) : kept A a z := by
  refine ⟨trivial,?_⟩
  intro j h
  have ltj := freshIncreases h
  have old {q e} (e' : j = pair q e) : Fits e (fresh a) := by
    apply Fits.raise _ ltj
    exact fits (by rw [e']; exact snd_lt_pair ..)
  rcases t.2 j h with pos | (⟨q,e,g,r,n⟩|⟨i,q,e,f,g,r,n⟩)
  · left
    intro q e eq
    rw [← unchanged (old eq) l step]
    exact pos _ _ eq
  · right
    left
    refine ⟨q,e,g,r,?_⟩
    rw [← unchanged (old g) l step]
    exact n
  right
  right
  refine ⟨i,q,e,f,g,r,?_⟩
  rw [← unchanged ((old g).change ltj r) l step]
  exact n

#print axioms askBinder
#print axioms keptOff
end LTF.DESCENT.Trial
