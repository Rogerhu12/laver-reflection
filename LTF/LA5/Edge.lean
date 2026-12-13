import LTF.Endpoint.Fixed

/-! The fixed raw relation has a distinguished empty row. Every
inhabited row contains its label, even before assuming trial legality. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {M : Type} [Ops M]

def rootName : M := pair (num 0) (num 0)

private theorem isRecord (ρ : Fin 8 → M) (z k a x t : M)
    (h : sat (ext t (ext x (ext a (ext k (ext z ρ))))) E.Coded.readAt) :
    sat (ext z ρ) q.record := by
  simp only [E.Coded.readAt, E.Coded.usingZ, E.Coded.lookup, hide, sat_ex, sat_and] at h
  obtain ⟨s,b,n,d,p,w,l,v,trial,recEq,_⟩ := h
  change sat _ E.Coded.record
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub]
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and]
  exact ⟨s,b,n,d,p,w,l,v,trial,recEq⟩

open LTF.G.UnitPA.Coded (tests parameters visitTest)
open LTF.D.Internal (readF)
open LTF.D.Internal.Supply (radix)

private theorem consTests {n : Nat} (σ : Fin n → M) (a : Form n) (l : List (Form n)) :
    sat σ (tests (a :: l)) ↔ sat σ a ∧ sat σ (tests l) := sat_and σ a (tests l)

variable [IsPA M]

/-- The visit keeps its own witnesses. Only the two column checks
need a syntactic substitution once the field reads are projected. -/
private theorem sameVisit (ρ : Fin 11 → M) (t x y : M) :
    sat (ext t (ext x ρ)) visit → sat (ext t (ext y ρ)) visit := by
  intro h
  simp only [visit, hide, sat_ex] at h ⊢
  obtain ⟨s,H,n,b,p,X,o,po,T,c,r,w,A,C,S,h⟩ := h
  refine ⟨s,H,n,b,p,X,o,po,T,c,r,w,A,C,S,?_⟩
  let env (v : M) := ext S (ext C (ext A (ext w (ext r (ext c (ext T (ext po
    (ext o (ext X (ext p (ext b (ext n (ext H (ext s (ext t (ext v ρ))))))))))))))))
  let del : Laver.Arith.Sub 28 28 := fun j => if j.val = 16 then .num 0 else .var j
  have move (f : Form 28) (hf : f = f.sub del) : sat (env x) f → sat (env y) f := by
    rw [hf,sat_sub,sat_sub]
    have eq : (fun j => val (env x) (del j)) = (fun j => val (env y) (del j)) := by
      funext j
      match j with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩
      | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩
      | ⟨15,_⟩ | ⟨16,_⟩ => rfl
      | ⟨j+17,_⟩ => unfold del; split <;> rfl
    rw [eq]
    exact id
  simp only [parameters,consTests,sat_read] at h ⊢
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,Eq.refl (num 0 : M)⟩
  · exact move (readF (radix (.var 14) (.var 13)) (.var 9) (.var 15) (.var 6)) rfl h.2.2.2.1
  · exact move (visitTest (.var 14) (.var 13) (.var 12) (.var 11) (.var 8) (.var 7)
      (.var 4) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0)) rfl h.2.2.2.2.1

private theorem replaceVisit (ρ : Fin 8 → M) (z k a x t y : M)
    (neg : ¬sat (ext z ρ) q.record)
    (h : sat (ext t (ext x (ext a (ext k (ext z ρ))))) source.visit) :
    sat (ext t (ext y (ext a (ext k (ext z ρ))))) source.visit := by
  change sat (ext t (ext x (ext a (ext k (ext z ρ))))) (reading E.Coded.readAt) at h
  change sat (ext t (ext y (ext a (ext k (ext z ρ))))) (reading E.Coded.readAt)
  simp only [reading,sat_and,sat_lift,sat] at h ⊢
  by_cases tag : sat (ext z ρ) truthTag
  · exact ⟨fun _ => sameVisit _ t x y (h.1 tag),fun h' => (h' tag).elim⟩
  · exact (neg (isRecord ρ z k a x t (h.2 tag))).elim

private theorem noRecord (ρ : Fin 8 → M) : ¬sat (ext rootName ρ) q.record := by
  intro h
  change sat _ E.Coded.record at h
  rw [E.Coded.record, sat_sub, sat_sub, sat_sub, E.Coded.onTriple, sat_sub,
    sat_sub, sat_sub] at h
  simp only [E.Coded.rawRecord, hide, sat_ex, E.Coded.Data.equations, sat_and] at h
  obtain ⟨s,b,n,d,p,w,l,v,_,e⟩ := h
  let rest : Fin 9 → M := ext n (ext d (ext w (ext (num 3) (ext (num 4)
    (ext p (ext l (ext (num 1) (ext (num 2) Fin.elim0))))))))
  have eq : pair (num 0) (num 0) = pair s (pair b (A.Model.pack rest)) := e
  have pos := pair_pos b (A.Model.pack rest)
  rw [← (pair_inj eq).2] at pos
  exact lt_irrefl _ pos

private theorem outsideRoot (ρ : Fin 8 → M) (x z : M)
    (neg : ¬sat (ext z ρ) q.record) (h : sat (ext x (ext z ρ)) outside) :
    sat (ext rootName (ext z ρ)) outside := by
  change sat (ext x (ext z ρ)) source.edge at h
  change sat (ext rootName (ext z ρ)) source.edge
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at h ⊢
  by_cases hx : sat (ext x (ext z ρ)) numeric
  · obtain ⟨u,v,_,eq,uv⟩ := (numeric_spec ρ x z).mp hx
    exact fun ne => (ne ((numeric_spec ρ rootName z).mpr
      ⟨num 0,v,rfl,eq,lt_of_le_of_lt (zero_le u) uv⟩)).elim
  intro _
  have read := h hx
  have ran := source.answer_domain ρ _ _ _ _ read
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ x z).mp ran
  have ran' : sat (ext rootName (ext z ρ)) source.range :=
    (source.range_spec ρ rootName z).mpr ⟨p,hp,
      number_below (ext rootName (ext p ρ)) (.var 0) (.var 1) (num 0) rfl⟩
  rw [I.Query.read,sat_inst] at read ⊢
  have u := (sat_and ..).mp read
  refine (sat_and ..).mpr ⟨?_, replaceVisit ρ z _ _ x _ rootName neg u.2⟩
  apply (sat_lift ..).mpr
  exact (sat_and ..).mpr ⟨rfl,(I.sat_skip ..).mpr ((I.sat_skip ..).mpr ran')⟩

private theorem emptyEdge (ρ : Fin 8 → M) (x : M) :
    ¬sat (ext x (ext rootName ρ)) edge := by
  intro h
  have hneg : ¬sat (ext x (ext rootName ρ)) q.record.lift :=
    fun u => noRecord ρ ((sat_lift ..).mp u)
  have out : sat (ext x (ext rootName ρ)) source.edge := ((sat_and ..).mp h).2 hneg
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at out
  have notNum : ¬sat (ext x (ext rootName ρ)) numeric := by
    intro hx
    obtain ⟨u,v,_,eq,uv⟩ := (numeric_spec ρ x rootName).mp hx
    have ev : num 0 = v := (pair_inj eq).2
    rw [← ev] at uv
    exact not_lt_zero _ uv
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ x rootName).mp
    (source.answer_domain ρ _ _ _ _ (out notNum))
  obtain ⟨t,_,eq⟩ := (positive_spec ρ p rootName).mp hp
  have pos := pair_pos p t
  rw [← (pair_inj eq).1] at pos
  exact lt_irrefl _ pos

private theorem rootEdge (ρ : Fin 8 → M) (x z : M)
    (h : sat (ext x (ext z ρ)) edge) : sat (ext rootName (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  refine ⟨fun recEq => ?_,fun neg => outsideRoot ρ x z neg (h.2 neg)⟩
  have k := h.1 recEq
  rw [cut,sat_ex] at k ⊢
  obtain ⟨⟨b,hb⟩,foundAt⟩ := k
  rw [sat_and,I.sat_skip] at hb
  refine ⟨⟨b,(sat_and ..).mpr ⟨(I.sat_skip ..).mpr hb.1,?_⟩⟩,foundAt⟩
  rw [sat_sub,sat_sub]
  exact number_below _ (.var 0) (.var 1) (num 0) rfl

/-- Change just the candidate member. The orbit and the bound on the
row label are insensitive to this slot. -/
private theorem lowerRoot (ρ : Fin 8 → M) (x y : M) (i : Nat) (hi : i = 9 ∨ i = 8)
    (h : sat (ext x (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10)) :
    sat (ext rootName (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10) := by
  simp only [Signs.below,someF,both,sat_ex,sat_and,Signs.get,sat_read] at h ⊢
  obtain ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,cell⟩ := h
  let env := fun b : M => ext v (ext u (ext l (ext p (ext t (ext s (ext b (ext y ρ)))))))
  have move (f : Form 16)
      (hf : f = f.sub (fun j => if j.val = 6 then .num 0 else .var j)) :
      sat (env x) f → sat (env rootName) f := by
    rw [hf,sat_sub,sat_sub]
    have e : (fun j : Fin 16 => val (env x) (if j.val = 6 then .num 0 else .var j)) =
        (fun j : Fin 16 => val (env rootName) (if j.val = 6 then .num 0 else .var j)) := by
      funext j
      match j with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
      | ⟨i+7,_⟩ => split <;> rfl
    rw [e]
    exact id
  refine ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,?_,?_⟩
  · exact move (orbit (.var 5) (.var 4) (.var 3) (.var 9) (.var 1) (.var 0)) rfl path
  · rcases hi with rfl|rfl
    · exact number_below (env rootName) (.var 6) (.var 0) (num 0) rfl
    · change sat (env x) (cellBelow (.var 7) (.var 0)) at cell
      change sat (env rootName) (cellBelow (.var 7) (.var 0))
      simp only [cellBelow,sat_ex,sat_and,sat,sat_read,val_lift] at cell ⊢
      exact cell

omit [IsPA M] in
private theorem edgeAt (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) ↔
    sat (ext x (ext y ρ)) edge := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ edge)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩
  | ⟨8,_⟩ | ⟨9,_⟩ => rfl
  | ⟨j+10,h⟩ => omega

theorem rooted (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) Signs.interior →
      sat (ext rootName (ext y ρ)) Signs.interior := by
  simp only [Signs.interior,both,sat_and]
  rintro ⟨hx,hy,h⟩
  exact ⟨lowerRoot ρ x y 9 (.inl rfl) hx,lowerRoot ρ x y 8 (.inr rfl) hy,
    (edgeAt ρ rootName y).mpr (rootEdge ρ x y ((edgeAt ρ x y).mp h))⟩

theorem emptyRoot (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext rootName ρ)) Signs.interior := by
  simp only [Signs.interior,both,sat_and]
  rintro ⟨_,_,h⟩
  exact emptyEdge ρ x ((edgeAt ρ x rootName).mp h)

end LTF.LA5
