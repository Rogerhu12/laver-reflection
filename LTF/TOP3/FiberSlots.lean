import LTF.TOP3.FiberGraph

/-! T3-R. Realize the slot laws, including equality of composites
on *all* low digits. The table used for binary transport and the
cyclic table used for the action have the same level and code. -/
namespace LTF.TOP3.Command.Low
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Entry Digit dpAct dpEntry)
open LTF.TOP3.Trial.Binary (Rem remainder fixed inject reduceInput bitTransport)
variable {M : Type} [Ops M] [IsPA M] {s t h p q i j k u v x y z a b w : M}

variable {T : Table s t}

private theorem extend (o : Ok s u x) (m : le u v) (l : lt v s) : Ok s v x := by
  obtain ⟨_,i,b,rfl,c,d⟩ := o
  exact ⟨l,i,b,rfl,lt_of_lt_of_le c m,d⟩

private theorem valid (o : Ok s u x) (r : Row T h j) (m : lt (T.action j u) s) :
    Ok s (T.action j u) (push s t j x) := by
  obtain ⟨l,i,b,rfl,c,d⟩ := o
  have n := lt_of_le_of_lt (T.act_mono (le_of_lt c)) m
  obtain ⟨w,k⟩ := remainder (T.action j i) (T.star j b)
  exact ⟨m,_,w,push_eq T r.small (lt_trans c l) n d k,T.act_strict n c,k.1⟩

private theorem fixedAt (H : Trial.Table s t) (o : Ok s u x) (r : Row T u j) :
    push s t j x = x := by
  obtain ⟨l,i,b,rfl,c,d⟩ := o
  have eq := r.fix i c
  have m := lt_trans c l
  have f : ∀ k, lt k i → Act s t j k k := by
    intro k k₀
    have z := lt_trans k₀ m
    exact (T.graph r.small _ _).mpr ⟨z,z,r.fix _ (lt_trans k₀ c)⟩
  obtain ⟨w,k⟩ := remainder i (T.star j b)
  have e := (T.star_def r.small (lt_trans d (pow_lt_pow_two m)) _).mpr rfl
  have g := fixed H r.small f d (le_of_lt m) e k
  have b' : lt (T.action j i) s := by rw [eq]; exact m
  have k' : Rem (T.action j i) (T.star j b) w := by rw [eq]; exact k
  rw [push_eq T r.small m b' d k',eq,g]

private theorem composeAt (H : Trial.Table s t) (o : Ok s u x) (p₀ : Row T h p)
    (q₀ : Row T h q) (g : Compose T p q j) (m : lt (T.action j u) s) :
    push s t p (push s t q x) = push s t j x := by
  obtain ⟨l,i,b,rfl,c,d⟩ := o
  have ib := lt_trans c l
  have jb := lt_of_le_of_lt (T.act_mono (le_of_lt c)) m
  have pb : lt (T.action p (T.action q i)) s := by rw [← g.action]; exact jb
  have qb := lt_of_le_of_lt (T.act_ge (T.action_bound q i) p) pb
  obtain ⟨v,k⟩ := remainder (T.action q i) (T.star q b)
  obtain ⟨w,bw⟩ := remainder (T.action p (T.action q i)) (T.star p (T.star q b))
  have rem : Rem (T.action j i) (T.star j b) w := by rw [g.action,g.law]; exact bw
  have f := (T.graph p₀.small _ _).mpr ⟨qb,pb,rfl⟩
  have e := (T.star_def p₀.small (T.star_lt q b) _).mpr rfl
  have z := (T.star_def p₀.small (lt_trans k.1 (pow_lt_pow_two qb)) _).mpr rfl
  have r := reduceInput H p₀.small (T.star_lt q b) f k e z bw
  rw [push_eq T q₀.small ib qb d k,push_eq T p₀.small qb pb k.1 r,
    push_eq T g.small ib jb d rem,g.action]

noncomputable def slots (T : Table s t) (H : Trial.Table s t) (h : M) : Slots T h M where
  ok := Ok s
  push := push s t
  extend := extend
  valid := valid
  unit := fun o => fixedAt H o (Row.zero T (le_of_lt o.1))
  mul := composeAt H
  fixed := fixedAt H

theorem okDef (T : Table s t) (H : Trial.Table s t) (h : M) :
    Definable₂ (slots T H h).ok := ok_def s

theorem bound (T : Table s t) (H : Trial.Table s t) (h : M) :
    ∀ {u x}, (slots T H h).ok u x → lt x (pair s (pow (num 2) s)) := by
  rintro u x ⟨l,i,b,rfl,c,d⟩
  exact pair_lt_pair (lt_trans c l) (lt_trans d (pow_lt_pow_two (lt_trans c l)))

theorem pushDef (T : Table s t) (H : Trial.Table s t) (h : M) :
    Definable₄ (fun j x y (_ : M) => (slots T H h).push j x = y) := push_def s t

#print axioms slots
#print axioms pushDef
end LTF.TOP3.Command.Low
