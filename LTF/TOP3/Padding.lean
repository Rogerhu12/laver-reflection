import LTF.TOP3.Offset
import LTF.TOP2.QuotientReading

/-!
# Reading a typed cut in the full arithmetic domain

Every excluded arithmetic name is an isolated self-loop. Thus its
singleton row is falling. A retained name has exactly its original
neighbours, and any code witnessing similarity between retained names
must itself be retained.
-/
namespace LTF.TOP3.Offset.Family
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (un atUn)
open LTF.G (W Sim Reads)
variable {M : Type} [Ops M] (A : Family M) (t : M)

/-- An edge incident to an excluded name is its isolated self-loop. -/
def pad (x y : M) := (A.cut t x ∧ A.cut t y ∧ A.edge x y) ∨ (x = y ∧ ¬ A.cut t x)

theorem initial : G.Initial (A.rel t) (A.pad t) (fun x : A.Tag t => x.val) := by
  refine ⟨fun _ _ eq => Subtype.ext eq,?_,?_⟩
  · intro x y
    exact ⟨fun e => .inl ⟨x.property,y.property,e⟩,
      fun e => e.elim (fun h => h.2.2) (fun h => (h.2 x.property).elim)⟩
  · intro y z e
    rcases e with h|⟨eq,miss⟩
    · exact ⟨⟨z,h.1⟩,rfl⟩
    · exact (miss (eq.symm ▸ y.property)).elim

theorem follow {x y : M} (hx : A.cut t x) (e : A.pad t x y) :
    A.cut t y ∧ A.edge x y :=
  e.elim (fun m => m.2) (fun m => (m.2 hx).elim)

theorem outside {x : M} (miss : ¬ A.cut t x) : ¬ W (A.pad t) x := by
  have loop : A.pad t x x := .inr ⟨rfl,miss⟩
  intro good
  apply good
  refine ⟨x,loop,?_⟩
  intro z e
  rcases e with h | ⟨eq,_⟩
  · exact (miss h.2.1).elim
  · subst z
    exact ⟨x,loop,loop⟩

theorem good (x : A.Tag t) : W (A.pad t) x.val ↔ W (A.rel t) x := by
  apply not_congr
  constructor
  · rintro ⟨s,xs,fall⟩
    obtain ⟨c,d⟩ := A.follow t x.property xs
    let u : A.Tag t := ⟨s,c⟩
    refine ⟨u,d,?_⟩
    intro z e
    obtain ⟨w,ws,wz⟩ := fall z.val (((A.initial t).edge z u).mp e)
    obtain ⟨v,rfl⟩ := (A.initial t).down z w wz
    exact ⟨v,((A.initial t).edge v u).mpr ws,((A.initial t).edge v z).mpr wz⟩
  · rintro ⟨s,xs,fall⟩
    refine ⟨s.val,((A.initial t).edge x s).mp xs,?_⟩
    intro z e
    obtain ⟨v,rfl⟩ := (A.initial t).down s z e
    obtain ⟨w,ws,wz⟩ := fall v (((A.initial t).edge v s).mpr e)
    exact ⟨w.val,((A.initial t).edge w s).mp ws,((A.initial t).edge w v).mp wz⟩

theorem reads {q x y : A.Tag t} :
    Reads (A.pad t) q.val x.val y.val ↔ Reads (A.rel t) q x y := by
  refine ⟨?_,(A.initial t).read_up⟩
  rintro ⟨p,pq,op⟩
  obtain ⟨w,rfl⟩ := (A.initial t).down q p pq
  obtain ⟨u,v,a,b,m⟩ := (A.initial t).pair_down (p := w) op
  have ex : u = x := Subtype.ext a
  have ey : v = y := Subtype.ext b
  subst u
  subst v
  exact ⟨w,((A.initial t).edge w q).mpr pq,m⟩

theorem similar (x y : A.Tag t) :
    Sim (A.pad t) x.val y.val ↔ Sim (A.rel t) x y := by
  refine ⟨?_,(A.initial t).sim_up⟩
  rintro ⟨q,bis,⟨p,pq,u,v,one,two,pair⟩⟩
  have hu := (A.follow t x.property ((one x.val).mpr (.inl rfl))).1
  have hp := (A.follow t hu ((pair u).mpr (.inl rfl))).1
  have hq := (A.follow t hp pq).1
  let z : A.Tag t := ⟨q,hq⟩
  refine ⟨z,?_,(A.reads t (q := z) (x := x) (y := y)).mp ⟨p,pq,u,v,one,two,pair⟩⟩
  intro a b read
  have m := bis a.val b.val ((A.reads t).mpr read)
  constructor
  · intro w left
    obtain ⟨c,cb,e⟩ := m.1 w.val (((A.initial t).edge w a).mp left)
    obtain ⟨d,rfl⟩ := (A.initial t).down b c cb
    exact ⟨d,((A.initial t).edge d b).mpr cb,(A.reads t).mp e⟩
  · intro w right
    obtain ⟨c,ca,e⟩ := m.2 w.val (((A.initial t).edge w b).mp right)
    obtain ⟨d,rfl⟩ := (A.initial t).down a c ca
    exact ⟨d,((A.initial t).edge d a).mpr ca,(A.reads t).mp e⟩

variable {a : I.Levels} {ρ : Fin 8 → M}

def padded (a : I.Levels) (u : Form 9) : I.Levels :=
  let e : Form 10 := .imp (.neg (.and (un 2 u 0) (.and (un 2 u 1) a.edge)))
    (.and (.eq (.var 0) (.var 1)) (.neg (un 2 u 0)))
  {a with edge := e, upper := Endpoint.Raw.well e, sim := Endpoint.Raw.sim e}

theorem padded_edge {u : Form 9}
    (cut : ∀ x, sat (ext x ρ) u ↔ A.cut t x)
    (mem : ∀ x y, LTF.L1.Rows.edge a ρ x y ↔ A.edge x y) :
    LTF.L1.Rows.edge (padded a u) ρ = A.pad t := by
  funext x y
  apply propext
  change sat (ext x (ext y ρ)) (.imp (.neg (.and (un 2 u 0) (.and (un 2 u 1) a.edge)))
    (.and (.eq (.var 0) (.var 1)) (.neg (un 2 u 0)))) ↔ _
  rw [sat,sat,← Classical.or_iff_not_imp_left,sat_and,sat_and,sat_and]
  simp only [sat, atUn 2]
  change (sat (ext x ρ) u ∧ sat (ext y ρ) u ∧ LTF.L1.Rows.edge a ρ x y) ∨
    (x = y ∧ ¬ sat (ext x ρ) u) ↔ _
  exact or_congr (and_congr (cut x) (and_congr (cut y) (mem x y)))
    (and_congr Iff.rfl (not_congr (cut x)))

/-- A single fixed formula for the padded edge, and the original two
raw decoders. No semantic assumption about representatives is needed. -/
structure Guard (a : I.Levels) (ρ : Fin 8 → M) : Prop where
  raw : LTF.L1.Rows.edge a ρ = A.pad t
  upper : a.upper = Endpoint.Raw.well a.edge
  sim : a.sim = Endpoint.Raw.sim a.edge

theorem guardOfRaw {u : Form 9}
    (cut : ∀ x, sat (ext x ρ) u ↔ A.cut t x)
    (mem : ∀ x y, LTF.L1.Rows.edge a ρ x y ↔ A.edge x y) :
    A.Guard t (padded a u) ρ :=
  ⟨A.padded_edge t cut mem,rfl,rfl⟩

theorem onCut (g : A.Guard t a ρ)
    (down : ∀ w x, A.cut t x → A.edge w x → A.cut t w)
    {x : M} (hx : A.cut t x) (w : M) : LTF.L1.Rows.edge a ρ w x ↔ A.edge w x := by
  rw [g.raw]
  exact ⟨fun k => k.elim (fun e => e.2.2) (fun ⟨e,n⟩ => (n (e.symm ▸ hx)).elim),
    fun e => .inl ⟨down w x hx e,hx,e⟩⟩

theorem typed (g : A.Guard t a ρ) (x : M) :
    sat (ext x ρ) a.upper ↔ ∃ h : A.cut t x, W (A.rel t) ⟨x,h⟩ := by
  rw [g.upper]
  refine (LV.wellAt a.edge ρ x).trans ?_
  change W (LTF.L1.Rows.edge a ρ) x ↔ _
  rw [g.raw]
  constructor
  · intro w
    by_cases e : A.cut t x
    · exact ⟨e,(A.good t ⟨x,e⟩).mp w⟩
    · exact (A.outside t e w).elim
  · rintro ⟨e,w⟩
    exact (A.good t ⟨x,e⟩).mpr w

theorem equality (g : A.Guard t a ρ) (x y : A.Tag t) :
    sat (ext x.val (ext y.val ρ)) a.sim ↔ Sim (A.rel t) x y := by
  rw [g.sim]
  refine (LV.simAt a.edge ρ x.val y.val).trans ?_
  change Sim (LTF.L1.Rows.edge a ρ) x.val y.val ↔ _
  rw [g.raw]
  exact A.similar t x y

def reading (L : G.Level (A.rel t)) (g : A.Guard t a ρ) :
    TOP3.Reading a ρ L.mem where
  link d X := ∃ h : A.cut t d, ∃ p : W (A.rel t) ⟨d,h⟩, L.cls ⟨d,h⟩ p = X
  typed d := by
    rw [A.typed t g]
    exact ⟨fun ⟨h,p⟩ => ⟨_,h,p,rfl⟩,fun ⟨_,h,p,_⟩ => ⟨h,p⟩⟩
  onto := by
    intro X
    obtain ⟨d,p,k⟩ := L.rep X
    exact ⟨d.val,d.property,p,k⟩
  same := by
    rintro d b X Y ⟨h,p,rfl⟩ ⟨k,q,rfl⟩
    exact (A.equality t g ⟨d,h⟩ ⟨b,k⟩).trans L.eq_cls.symm
  mem := by
    rintro d b X Y ⟨h,p,rfl⟩ ⟨k,q,rfl⟩
    constructor
    · rintro ⟨w,e,l,f,c⟩
      change LTF.L1.Rows.edge a ρ w b at e
      rw [g.raw] at e
      exact L.mem_cls.mpr ⟨⟨w,l⟩,f,(A.follow t l e).2,c⟩
    · intro e
      obtain ⟨w,f,pair,c⟩ := L.mem_cls.mp e
      refine ⟨w.val,?_,w.property,f,c⟩
      change LTF.L1.Rows.edge a ρ w.val b
      rw [g.raw]
      exact .inl ⟨w.property,k,pair⟩

#print axioms guardOfRaw
#print axioms reading
end LTF.TOP3.Offset.Family
