import LTF.TOP2.LanguagePath
import LTF.TOP2.TagDomain

/-!
# Static pair recognition on certified labels

The only data read by the doubleton formula are the numeric tag
and the unused cell entries carrying two child names. The parser
is functional on all arithmetic inputs. On certified names its
output coincides with the actual ordered-pair relation.

A probe may also compare the two coordinates for equality. The
upward transport theorem keeps this observation separate from the
profiles of the children.
-/
namespace LTF.TOP2.Scan
open Laver.Arith LTF.A.Model
open LTF.H6.Names.Code (alt sat_alt)
open LTF.G.UnitPA (first)
open LTF.G.UnitPA.Coded (path)
open TagAdmit (Dbl Shape Point relation shapeF shapeAt)
open TagLevel (reader)
open LabelProfiles (Same)
open Path (Ordered addr)

variable {M : Type} [Ops M]

/-- After binding the three numeric indices, the slots are
w,v,u,y,x,z. The universal comparison adds t at the front. -/
private def initial : Form 11 :=
  .ex (.ex (.ex
    (.and (.eq (.var 5) (G.UnitPA.pack (.num 0) (.var 2)))
      (.and (.eq (.var 4) (G.UnitPA.pack (.num 0) (.var 1)))
        (.and (.eq (.var 3) (G.UnitPA.pack (.num 0) (.var 0)))
          (.all (.iff (.lt (.var 0) (.var 3))
            (alt (.eq (.var 0) (.var 2)) (.eq (.var 0) (.var 1))))))))))

def D : Form 11 :=
  alt initial (alt (shapeF (.var 2) (.var 1) (.var 0))
    (shapeF (.var 2) (.var 0) (.var 1)))

theorem atD (ρ : Fin 8 → M) (z x y : M) :
    sat (ext y (ext x (ext z ρ))) D ↔ Dbl z x y := by
  simp only [D,initial,sat_alt,sat_ex,sat_and,sat_iff,sat,shapeAt] <;> rfl

theorem parse (ρ : Fin 8 → M) (z x y : M) :
    Ordered D ρ z x y ↔ ∃ u v, Dbl z u v ∧ Dbl u x x ∧ Dbl v x y := by
  simp only [Path.ordered_iff,atD]

def Q (f P : Form 10) := Path.probe f D P

def reflexive : Form 10 :=
  .ex (Path.ternary 3 (Path.ordered D) 1 0 0)

theorem atReflexive (ρ : Fin 8 → M) (z i : M) :
    sat (ext z (ext i ρ)) reflexive ↔ ∃ x, Ordered D ρ z x x := by
  simp only [reflexive,sat_ex,Path.atTernary 3] <;> rfl

variable [IsPA M]

private theorem mismatch {z u x y : M} (eq : z = pair (num 0) u)
    (h : Shape z x y) : False := by
  obtain ⟨m,b,r,e⟩ := h
  have tall := pair_pos m (TagAdmit.tail x y)
  rw [← (pair_inj (eq.symm.trans e)).1] at tall
  exact lt_irrefl _ tall

private theorem swap {z x y : M} (h : Dbl z x y) : Dbl z y x := by
  rcases h with ⟨u,v,w,e,a,b,h⟩ | s | s
  · exact .inl ⟨u,w,v,e,b,a,fun t => (h t).trans or_comm⟩
  · exact .inr (.inr s)
  · exact .inr (.inl s)

private theorem member {z a b x y : M} (s : Dbl z a b) (t : Dbl z x y) :
    a = x ∨ a = y := by
  rcases s with ⟨u,v,w,e,ha,_,h⟩ | s | s
  · rcases t with ⟨i,j,k,g,hx,hy,r⟩ | t | t
    · have same : u = i := (pair_inj (e.symm.trans g)).2
      have small : lt v i := same ▸ (h v).mpr (.inl rfl)
      rcases (r v).mp small with hv|hv
      · exact .inl ((ha.trans (congrArg (pair (num 0)) hv)).trans hx.symm)
      · exact .inr ((ha.trans (congrArg (pair (num 0)) hv)).trans hy.symm)
    · exact (mismatch e t).elim
    · exact (mismatch e t).elim
  · rcases t with ⟨_,_,_,e,_⟩ | t | t
    · exact (mismatch e s).elim
    · exact .inl (TagAdmit.shapeUnique s t).1
    · exact .inr (TagAdmit.shapeUnique s t).1
  · rcases t with ⟨_,_,_,e,_⟩ | t | t
    · exact (mismatch e s).elim
    · exact .inr (TagAdmit.shapeUnique s t).2
    · exact .inl (TagAdmit.shapeUnique s t).2

private def child (x z : M) := ∃ y, Dbl z x y

private theorem binary {z x y : M} (h : Dbl z x y) : G.Double child x y z := by
  intro w
  refine ⟨fun ⟨_,d⟩ => member d h,?_⟩
  rintro (rfl|rfl)
  · exact ⟨_,h⟩
  · exact ⟨_,swap h⟩

private theorem asPair {ρ : Fin 8 → M} {z x y : M} (op : Ordered D ρ z x y) :
    G.OP child x y z := by
  obtain ⟨u,v,a,b,c⟩ := (parse ρ z x y).mp op
  exact ⟨u,v,binary b,binary c,binary a⟩

theorem functional (ρ : Fin 8 → M) : Path.Functional D ρ :=
  fun _ _ _ _ _ h g => G.op_unique (asPair h) (asPair g)

theorem runUnique (ρ : Fin 8 → M) (k : M) :
    ∀ z x y, Path.Run D ρ k z x → Path.Run D ρ k z y → x = y :=
  Path.unique D ρ (Path.deterministic D ρ (functional ρ)) k

variable (f P : Form 10) (ρ : Fin 8 → M) (p : M) (hp : sat (ext p ρ) (first path))

include hp in
theorem typed (z : Point f P ρ) {x y : M} (h : Ordered D ρ z.val x y) :
    TagAdmit.Admit f P ρ x ∧ TagAdmit.Admit f P ρ y := by
  obtain ⟨u,v,pair',_,right⟩ := (parse ρ _ _ _).mp h
  exact TagAdmit.children f P ρ p hp (TagAdmit.children f P ρ p hp z.property pair').2 right

include hp in
theorem orderedAt (z x y : Point f P ρ) :
    Ordered D ρ z.val x.val y.val ↔ G.OP (relation f P ρ) x y z := by
  rw [parse]
  constructor
  · rintro ⟨u,v,top,l,r⟩
    obtain ⟨hu,hv⟩ := TagAdmit.children f P ρ p hp z.property top
    let a : Point f P ρ := ⟨u,hu⟩
    let b : Point f P ρ := ⟨v,hv⟩
    exact ⟨a,b,(TagAdmit.double_iff f P ρ p hp a x x).mp l,
      (TagAdmit.double_iff f P ρ p hp b x y).mp r,
      (TagAdmit.double_iff f P ρ p hp z a b).mp top⟩
  · rintro ⟨u,v,l,r,top⟩
    exact ⟨u.val,v.val,(TagAdmit.double_iff f P ρ p hp z u v).mpr top,
      (TagAdmit.double_iff f P ρ p hp u x x).mpr l,
      (TagAdmit.double_iff f P ρ p hp v x y).mpr r⟩

private theorem shorter (k c t j : M) :
    lt (addr k t j) (addr (S k) (pair c t) j) :=
  pair_lt_pair (lt_succ_self k)
    (mul_lt_mul_of_pos_right (pow_lt_pow_two (snd_lt_pair c t))
      (zero_lt_succ (mul (num 2) j)))

private theorem move (d z w x y a b : M)
    (op : Ordered D ρ z x y) (op' : Ordered D ρ w a b)
    (basic : Same (Probes.probe f reader P) ρ (Probes.bound d) z w)
    (left : Same (Q f P) ρ d x a) (right : Same (Q f P) ρ d y b)
    (i : M) (hi : lt i d) (h : sat (ext z (ext i ρ)) (Q f P)) :
    sat (ext w (ext i ρ)) (Q f P) := by
  obtain ⟨k,t,j,v,rfl,run,last⟩ := (Path.atProbe f D P ρ z i).mp h
  rcases zero_or_succ k with rfl|⟨k,rfl⟩
  · obtain ⟨rfl,rfl⟩ := pair_inj ((Path.zero D ρ _ _).mp run)
    apply (Path.origin f D P ρ w j).mpr
    rcases last with e|⟨s,rfl,yes⟩
    · exact .inl e
    · have low : lt s (addr (num 0) (num 0) (S s)) :=
        lt_trans (lt_succ_self _) (lt_trans (snd_lt_pair _ _) (snd_lt_pair _ _))
      exact .inr ⟨s,rfl,(basic s (lt_trans (lt_trans low hi) (snd_lt_pair _ _))).mp yes⟩
  · obtain ⟨u,step,_⟩ := (Path.shift D ρ _ _ _).mp run
    obtain ⟨c,s,_,_,_,eq,_⟩ := (Path.step_iff D ρ _ _).mp step
    have head : t = pair c s := (pair_inj eq).1
    subst t
    have small := lt_trans (shorter k c s j) hi
    obtain ⟨l,r,hop,branch⟩ := (Path.advance f D P ρ z k c s j).mp h
    obtain ⟨rfl,rfl⟩ := functional ρ z l r x y hop op
    refine (Path.advance f D P ρ w k c s j).mpr ⟨a,b,op',?_⟩
    rcases branch with ⟨e,hit⟩|⟨e,hit⟩
    · exact .inl ⟨e,(left _ small).mp hit⟩
    · exact .inr ⟨e,(right _ small).mp hit⟩

/-- To rebuild observations at a pair it suffices to retain the
primitive tests on its name and the path profiles of both inputs. -/
theorem lift (d z w x y a b : M)
    (op : Ordered D ρ z x y) (op' : Ordered D ρ w a b)
    (basic : Same (Probes.probe f reader P) ρ (Probes.bound d) z w)
    (left : Same (Probes.probe f reader (Q f P)) ρ (Probes.bound d) x a)
    (right : Same (Probes.probe f reader (Q f P)) ρ (Probes.bound d) y b) :
    Same (Probes.probe f reader (Q f P)) ρ d z w := by
  have l := Probes.extra f reader (Q f P) ρ d x a left
  have r := Probes.extra f reader (Q f P) ρ d y b right
  apply Path.ofObserved f P ρ (Q f P) d z w basic
  intro i hi
  exact ⟨move f P ρ d z w x y a b op op' basic l r i hi,
    move f P ρ d w z a b x y op' op (fun j hj => (basic j hj).symm)
      (fun j hj => (l j hj).symm) (fun j hj => (r j hj).symm) i hi⟩

#print axioms atD
#print axioms atReflexive
#print axioms functional
#print axioms runUnique
#print axioms typed
#print axioms orderedAt
#print axioms lift
end LTF.TOP2.Scan
